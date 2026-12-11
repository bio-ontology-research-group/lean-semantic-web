# RDFa Core 1.1 - Third Edition: Lean translation coverage

## Documents

- RDFa Core 1.1 - Third Edition, "Syntax and processing rules for embedding RDF through attributes", W3C Recommendation 17 March 2015, https://www.w3.org/TR/rdfa-core/ (fetched 10 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/rdfa/src/rdfa-core.html`, text extract `rdfa-core.txt`). The whole document: Sections 1-10, Appendices A-B (C-E are change log, acknowledgements, references).
- RDFa 1.1 Errata, https://www.w3.org/2010/02/rdfa/errata.html (saved as `src/errata.html`). One erratum for RDFa Core (missing closing quote in Example 123, also in 124, 126, 127); editorial only.
- RDFa 1.1 initial context, http://www.w3.org/2011/rdfa-context/rdfa-1.1 (Turtle, saved as `src/rdfa-1.1-context.ttl`; live document last updated 2020-05-09, so newer than the Recommendation). Used as data for Section 4.3/9.
- HTML+RDFa 1.1 - Second Edition, W3C Recommendation 17 March 2015, https://www.w3.org/TR/html-rdfa/ (saved as `src/html-rdfa.html`, text `src/html-rdfa.txt`). Sections 2, 3.1-3.5, 4 and 5 (host rules, `@datetime`, head/body, property copying, conformance, `xmlns:` back-compatibility).
- XHTML+RDFa 1.1 - Third Edition, https://www.w3.org/TR/xhtml-rdfa/ (`src/xhtml-rdfa.txt`) with the initial contexts http://www.w3.org/2011/rdfa-context/xhtml-rdfa-1.1 and html-rdfa-1.1 (`src/xhtml-rdfa-context.ttl`, `src/html-rdfa-context.ttl`): the 25 link-type terms.
- RFC 3986 (URI generic syntax, §5.2 and Appendix B) and RFC 3987 (IRIs, §2.2 grammar), saved as `src/rfc3986.txt`, `src/rfc3987.txt`.
- The RDFa 1.1 test suite, http://rdfa.info/test-suite/ (JavaScript front end; the files used are `https://rdfa.info/test-suite/test-cases/rdfa1.1/html5/NNNN.html` and `.sparql`, and the manifest `manifest.ttl`; about 130 documents downloaded to `src/suite/html5/`, never executed; 76 are translated by hand).
- XML 1.0 Fifth Edition, https://www.w3.org/TR/xml/ (saved as `src/xml10.html`): productions [4] `NameStartChar` and [4a] `NameChar`, used as the default character classes.
- Delegated to other documents (parameters): the Unicode name-character tables; lower-casing; BCP 47 language tags; Exclusive XML Canonicalization (XML literal serialisation); parsing of the host document and of vocabulary/initial-context documents; HTTP dereferencing; the time stamp for `dc:date`.
- Lean: `Owl2Verify/SemWeb/Full/Rdfa.lean` importing `Owl2Verify/SemWeb/Full/Rdfa/{Syntax,Xsd,Sequence,Context,Expansion,Examples,Rfc3987,Html,Schema,Parse,SuiteDocs,Suite,SuiteResults1-5,Checks}.lean`, namespace `Owl2Verify.SemWeb.Full.Rdfa`. There is no earlier fragment module for RDFa (the earlier audit's README lists RDFa as "Not audited").

## Summary

- 154 items in the inventory: 128 full, 10 simplified, 4 parameter, 12 omitted (before the completion pass: 132 items, 105 full, 6 simplified, 9 parameter, 12 omitted). The omitted ones are informative sections, host-language design rules, API-style caching advice, other specifications (RDFa 1.0 rules, HTML5 parsing) and the like.
- 5,778 lines of Lean in 17 files under `Rdfa/` (4,793 without the verbatim test documents) plus the module file; 164 theorems (all kernel-evaluated checks or structural lemmas, one per example, reading or test case; before: 2,634 lines, 70 theorems); no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`. `#print axioms` over all 164 theorems: 149 use `propext` only, 3 use `propext` and `Quot.sound`, 2 use `propext`, `Classical.choice` and `Quot.sound`, 10 use none. Character strings are `List Char` (macro `cs%`). The Lean files were compiled with `--tstack=16384` instead of 65536 because the larger thread stack could not be created on the loaded machine.
- Limits in plain words:
  1. What the document hands to other specifications is a parameter or a stand-in: the Unicode name-character tables and lower-casing, language-tag checking, Exclusive XML Canonicalization (a namespace-preserving serialiser stands in), HTML5 parsing and fragment serialisation (a reader for a well-formed subset), parsing of context and vocabulary documents, HTTP dereferencing. RFC 3986/3987 are transcribed (`Rfc3987.lean`) and installed by `Host.withRfc3987`; the older examples still run on the simple resolver.
  2. Vocabulary expansion is the six OWL 2 RL rules the document names, iterated to a fixpoint; the OWL 2 RDF-Based Semantics that §10.1.1 calls the formal definition is not modelled, and the fuel bound of the loop is argued, not proved.
  3. Where the text is ambiguous the model makes a stated choice (24 Observations). Two literal readings (processing starts at the document object; skipped elements do not pass on `@vocab`) give results that contradict other text (§5: @inlist "causes a list to be created"; HTML+RDFa Examples 7, 8, 10 rely on `@vocab` on a bare `div`); both readings are available as options and both are run. Processor warnings are collected for every attribute value of an element, whether or not the Sequence consults it. Of the official test suite, 76 cases are translated and pass; cases 0140, 0188, 0218 and 0219 are shown (`lit1`, `lit2`, `lit9`) to fail under the literal readings of Observations 1, 2 and 9, and the list cases 0221, 0224 and 0225 are expected to as well (not separately checked), so the sample runs with `Options.official`.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1-3 | Motivation, syntax overview, RDF terminology | - | omitted | Informative (§3 is marked non-normative); the RDF notions used by §7 are modelled in `Resource`, `Literal`, `Term`, `Triple`, `Graph`. |
| 2.2 | Examples 1-12 | `ex10`, `ex11`, `chk_ex10`, `ex12`, `chk_ex12` | full | Examples 10 and 12 checked; Examples 1-9 list no output triples. |
| 3.3-3.5 | Resources, plain literals with language, typed literals | `IRI`, `BNode`, `Resource`, `Literal`, `Term`, `Triple`, `Graph` | full | XML literals are typed literals with datatype `rdf:XMLLiteral`. |
| 4 | Conformance keywords, normative/non-normative parts | - | omitted | No formal content. |
| 4.1 | Output graph: "all possible triples generated by using the rules in the Processing Model section" | `process`, `outputGraph`, `Result.output` | full |  |
| 4.1 | Processor graph: informational, warning and error triples | `Result.processorGraph`, `processorGraphFrom` | full |  |
| 4.1 | Output and processor graphs are separate, MUST NOT be stored in the same graph | `Result` (separate fields), `chk_pg` | full | Combined retrieval only through `Result.retrieve`/`retrieveFor`. |
| 4.1 | Additional triples MUST NOT appear in the output graph | `process` | full | By construction only the Sequence emits into the output. |
| 4.1 | MUST preserve white space in plain and XML literals | `Node.textContent`, `chk_ex53` | full | Text is concatenated unchanged. |
| 4.1 | Media type determines the host language; unknown media type: process as application/xml | `hostFor` | full | The table of supported media types is a parameter. |
| 4.1 Note | Other mechanisms to determine the host language | - | omitted | "These mechanisms are unspecified." |
| 4.2 | Host language must include all facilities and required attributes in its content model | - | omitted | Concerns host language design; the abstract DOM has no content model. |
| 4.2 | Attributes in 'no namespace', otherwise via the XHTML namespace | `Attrs.get?` | simplified | Attributes are looked up by unqualified name; namespace-qualified forms are mapped to the unqualified name only for the XHTML namespace by `normXhtmlAttrs` (`Host.xhtmlNamespaceAttrs`). |
| 4.2 | Host's own definition of an attribute must keep RDFa processing possible | - | omitted | No formal content. |
| 4.2 | Host MAY specify an initial context (IRI mappings, terms, default vocabulary) | `Host.initPrefixes`, `Host.initTerms`, `Host.initVocab`, `Host.withContext` | parameter |  |
| 4.3 | XML+RDFa document MUST be well-formed XML | `xmlWfNode`, `xmlRdfaHostChecked`, `Host.documentErrors`, `chk_xml_wf` | simplified | Tree-level constraints (Name, unique attributes, no `<` in values, `Char`) raise `rdfa:DocumentError`; serialisation-level well-formedness is not expressible on a tree. |
| 4.3 | Attributes SHOULD be in 'no namespace' | `Attrs.get?` | simplified | As for 4.2. |
| 4.3 | XML+RDFa initial context: default terms and prefixes from rdfa-1.1, no default vocabulary | `xmlRdfaHost`, `rdfa11ContextGraph`, `rdfa11Context`, `rdfa11Context_extracted` | full | Data transcribed from the live context document (46 prefixes, 3 terms). |
| 4.3 | Base can be set by `@xml:base` | `Host.updateBase`, `xmlRdfaHost` | simplified | The Sequence never changes the base; modelled as a hook applied on entering an element (Observation 19). |
| 4.3 | Language set by `@xml:lang` | `Host.language` (default) | full |  |
| 5 | `@about`: SafeCURIEorCURIEorIRI | `RdfaAttr.about`, `RdfaAttr.valueType`, `evalAttrs` | full |  |
| 5 | `@content`: CDATA string | `RdfaAttr.content`, `propertyValue` | full |  |
| 5 | `@datatype`: TERMorCURIEorAbsIRI | `RdfaAttr.datatype`, `evalAttrs` | full | A blank node result is treated as an empty value (Observation 10). |
| 5 | `@href` (optional): IRI | `RdfaAttr.href`, `RdfaAttr.optional`, `evalIRI` | full |  |
| 5 | `@inlist`: value MUST be ignored; presence creates a list | `RdfaAttr.inlist`, `step9`, `step10`, `step11` | full | Only presence is tested. |
| 5 | `@prefix`: list of `NCName ':' ' '+ xsd:anyURI` | `RdfaAttr.prefix`, `parsePrefixTokens`, `parsePrefixAttr` | full | Malformed tokens are skipped. |
| 5 | `@property`: TERMorCURIEorAbsIRIs | `RdfaAttr.property`, `evalTermOrCurieOrAbsIRIs` | full |  |
| 5 | `@rel`: TERMorCURIEorAbsIRIs | `RdfaAttr.rel` | full |  |
| 5 | `@resource`: SafeCURIEorCURIEorIRI | `RdfaAttr.resource` | full |  |
| 5 | `@rev`: TERMorCURIEorAbsIRIs | `RdfaAttr.rev` | full |  |
| 5 | `@src` (optional): IRI | `RdfaAttr.src` | full |  |
| 5 | `@typeof`: TERMorCURIEorAbsIRIs | `RdfaAttr.typeof` | full |  |
| 5 | `@vocab`: IRI | `RdfaAttr.vocab`, `step2` | full |  |
| 5 Note | Attributes with no value, or a value that evaluates to no value | `evalAttrs`, `evalTermOrCurieOrAbsIRIs` | full |  |
| 5.1 | Roles of attributes | `Role`, `RdfaAttr.role` | full | `@xml:lang`/`@lang` belong to the host (`Host.language`). |
| 5.2 | `whitespace ::= (#x20 \| #x9 \| #xD \| #xA)+`; ignore leading/trailing white space in lists | `isWS`, `splitWSAux`, `wsTokens`, `chk_terms` | full | Single-valued attributes are not trimmed (Observation 24). |
| 6 | Expanded CURIE MUST be a syntactically valid IRI | `Host.isIRI`, `rfcIsIRIReference`, `Host.withRfc3987` | full | `evalCurie` rejects an expansion that fails `Host.isIRI`; the default is an approximate check, `Host.withRfc3987` installs the transcribed RFC 3987 grammar. |
| 6 | Lexical space of CURIE as defined by `curie`; value space the set of IRIs | `parseCurie`, `isCURIE` | full |  |
| 6 | Default prefix mapping is `http://www.w3.org/1999/xhtml/vocab#` | `xhvNS`, `Host.defaultPrefix` | full |  |
| 6 | No 'no prefix' mapping; host languages MUST NOT define one | `evalCurie` | full | A value without colon is never a CURIE. |
| 6 Note | XML default namespace MUST NOT be treated as the default prefix | `xmlnsMappings` | full | Only `xmlns:p` attributes are read. |
| 6 | `prefix ::= NCName` | `Host.isNCName`, `Host.ncStart`, `Host.ncChar` | full | Character classes are parameters (default XML 1.0 5th ed.). |
| 6 | `reference ::= ( ipath-absolute / ipath-rootless / ipath-empty ) [ "?" iquery ] [ "#" ifragment ]` | `Host.isIReference`, `defaultIsIReference`, `rReference` | full | The production is transcribed over the RFC 3987 grammar in `Rfc3987.lean`; the default remains the A.1 pattern. |
| 6 | `curie ::= [ [ prefix ] ':' ] reference` | `CurieSyn`, `parseCurie` | full | Ambiguous grammar; prefix reading preferred (Observation 12). |
| 6 | `safe_curie ::= '[' [ [ prefix ] ':' ] reference ']'` | `safeCurieInner`, `isSafeCURIE` | full |  |
| 6 | Context information for CURIE evaluation (four items) and their RDFa values | `CurieEnv` | full |  |
| 6 | `_` prefix generates bnodes; documents SHOULD NOT define it; processors MUST ignore a definition | `evalCurie`, `addMapping`, `chk_prefix_case` | full |  |
| 6 | Rule: empty prefix + reference uses the default prefix mapping; no mapping: not valid, ignored | `evalCurie`, `chk_74_notes` | full |  |
| 6 | Rule: non-empty prefix with in-scope mapping (case-insensitive) | `evalCurie`, `Host.lower`, `chk_prefix_case` | full | Lower-casing is a parameter (default ASCII). |
| 6 | Rule: no in-scope mapping: not a CURIE | `CurieOutcome.unboundPrefix` | full |  |
| 6.1 | Why CURIEs and not QNames | - | omitted | Non-normative. |
| 7 | Other processing orders must have the same effect as the DOM traversal | - | omitted | Meta-requirement on implementations. |
| 7.1 | Depth-first traversal from the document object, children in document order | `processNode`, `processNodes`, `processDocumentM` | full |  |
| 7.2 | Evaluation context: base, parent subject, parent object, IRI mappings, incomplete triples, list mapping, language, term mappings, default vocabulary | `EvalContext` | full |  |
| 7.2 | Local values: local IRI mappings, local incomplete triples, language, skip flag, new subject, current property value, current object resource, typed resource, local term mappings, local list mapping, local default vocabulary | `Local`, `propertyValue` | full | The current property value is computed in step 11, not stored; the commented-out recurse flag is not modelled. |
| 7.3 | Chaining (Examples 24-30) | `step5`, `step6`, `childContext`, `chk_ex24`, `chk_ex30` | full | Example 25-29 behaviour checked via Examples 88, 69-72. |
| 7.4 | Relative IRIs resolved by RFC 3987 §6.5 | `Host.resolve`, `rfc3986Resolve`, `chk_rfc3986_examples_holds` | full | The resolver of RFC 3986 §5.2 (Appendix B parser, remove_dot_segments, merge) is transcribed and checked on all 43 examples of §5.4; it is installed by `Host.withRfc3987`, the Host field stays a parameter. |
| 7.4 | Datatype IRI: "used as such" | `evalIRI` | full |  |
| 7.4 | SafeCURIEorCURIEorIRI: bracketed value evaluated as CURIE, ignored if not valid | `evalSafeCurieOrCurieOrIRI`, `chk_ex36_38`, `chk_ex39_40` | full |  |
| 7.4 | SafeCURIEorCURIEorIRI: otherwise CURIE if valid, else IRI | `evalSafeCurieOrCurieOrIRI` | full |  |
| 7.4 Notes | `@about=""` resolves to the base; `@about="[]"` is ignored | `chk_74_notes` | full |  |
| 7.4 | TERMorCURIEorAbsIRI: term, else CURIE, else absolute IRI, else ignored | `evalTermOrCurieOrAbsIRI`, `chk_terms` | full |  |
| 7.4 Note | All values ignored: attribute treated as empty | `evalTermOrCurieOrAbsIRIs` | full |  |
| 7.4 | Prefix mappings via `@prefix`; relative IRIs in a prefix are resolved when used | `evalCurie` | full | CURIE results are passed through `Host.resolve`. |
| 7.4.1 | Prefix mappings scoped to element and descendants; inner-most wins | `step3`, `childContext`, `chk_ex35` | full |  |
| 7.4.2 | General use of CURIEs (three kinds); empty value never a relative IRI | `evalSafeCurieOrCurieOrIRI`, `evalTermOrCurieOrAbsIRIs` | full | Examples 36-40 checked. |
| 7.4.3 | `term ::= NCNameStartChar termChar*`, `termChar ::= ( NameChar - ':' ) \| '/'` | `Host.isTermChars`, `Host.isTerm`, `chk_term_syntax` | full |  |
| 7.4.3 | Term to IRI: local default vocabulary; else term mappings case-sensitive then case-insensitive; else ignored | `TermEnv`, `evalTerm`, `chk_terms` | full |  |
| 7.4.4 | Attribute-to-datatype assignment | `RdfaAttr.valueType`, `evalAttrs` | full |  |
| 7.4.4 | Any value matching a defined term MUST be expanded (Examples 41/42) | `chk_ex41` | full |  |
| 7.4.5 | CURIE naming a bnode creates it; automatically created bnodes never collide with named ones; `_:` is one specific bnode | `BNode`, `gen_ne_named`, `fresh`, `chk_ex43`, `chk_74_notes` | full |  |
| 7.4.5 Note | Consistent bnode identifiers on retrieval | `BNode` | full | Identifiers are kept as they are. |
| 7.5 | Initial evaluation context (base, parent subject = base, parent object null, empty incomplete triples, empty list mapping, language null, IRI mappings / term mappings / default vocabulary from host) | `initialContext`, `initialState` | full |  |
| 7.5 | Processing begins at the document object | `processDocumentM`, `Options.startAtDocumentObject` | full | Literal reading is the default; the alternative is an option (Observation 1). |
| 7.5 | Step 1: initialise local values | `step1` | full |  |
| 7.5 | Step 2: `@vocab` sets / resets the local default vocabulary; `rdfa:usesVocabulary` triple | `step2`, `chk_ex10`, `chk_ex131` | full | Triple only for a non-empty value; object is the resolved IRI (Observation 5). |
| 7.5 | Step 3: IRI mappings from `@xmlns` (before) and `@prefix`; overwrite same name; lower-case; IRI not resolved | `step3`, `xmlnsMappings`, `parsePrefixAttr`, `addMapping` | full |  |
| 7.5 | Step 4: language information | `step4`, `Host.language`, `Host.validLang`, `chk_ex106` | full | Tag check is a parameter; an invalid tag is ignored (Observation 21). |
| 7.5 | Step 5 (no `@rel`/`@rev`), first alternative: `@property` without `@content`/`@datatype` | `step5` | full |  |
| 7.5 | Step 5, second alternative: subject from resource attributes, root, `@typeof` bnode, parent object, skip flag; typed resource | `step5` | full | Attribute "present" read as "yields a resource" for the choice of value (Observation 4). |
| 7.5 | Step 6 (`@rel`/`@rev`): new subject, current object resource, typed resource | `step6`, `chk_ex61`, `chk_ex66` | full |  |
| 7.5 | Step 7: `rdf:type` triples for the typed resource | `step7`, `chk_ex59` | full |  |
| 7.5 | Step 8: new list mapping when new subject differs from parent object | `step8`, `newMap` | full |  |
| 7.5 | Step 9: current object resource: list entries for `@rel` with `@inlist`; `@rel` triples (without `@inlist`); `@rev` triples | `step9`, `chk_ex118`, `chk_ex126` | full |  |
| 7.5 | Step 10: incomplete triples (list/none, forward, reverse) and new bnode as current object resource | `step10`, `Incomplete`, `chk_ex70`, `chk_ex127` | full | "predicates present" read as at least one evaluated IRI (Observation 22). |
| 7.5 | Step 11: current property value, seven cases (typed, plain for empty datatype, XML literal, plain from `@content`, resource, typed resource, plain) | `propertyValue`, `chk_ex108`, `chk_ex111`, `chk_ex113`, `chk_ex12`, `chk_ex68` | full | Language attached to every plain literal (Observation 6). |
| 7.5 | Step 11: XML literal serialisation by Exclusive XML C14N with in-scope namespace declarations | `Host.xmlLiteral`, `addNsDecls`, `xmlLiteralNs` | simplified | A namespace-preserving serialiser (sorted attributes, declarations for the used in-scope prefixes) stands in for Exclusive XML Canonicalization, which is a separate specification (Observation 32). |
| 7.5 | Step 11: value added to list (with `@inlist`) or triple (new subject, predicate, value) | `step11`, `chk_ex124` | full |  |
| 7.5 | Step 12: completing incomplete triples (none / forward / reverse) | `step12`, `chk_ex88`, `chk_ex91`, `chk_ex94` | full |  |
| 7.5 | Step 13: children's evaluation context, skip case | `childContext`, `Options.skipKeepsLocalVocab` | full | Literal reading is the default (Observation 2). |
| 7.5 | Step 13: children's evaluation context, non-skip case (seven members) | `childContext`, `childContext_base`, `childContext_parentObject`, `childContext_termMappings` | full | Term mappings are inherited (the line is commented out in the Recommendation). |
| 7.5 | Step 14: list triples for lists instantiated on the element (empty: `rdf:nil`; else `rdf:first`/`rdf:rest` chain and head triple) | `step14`, `genList`, `restChain`, `chk_ex124`, `chk_ex127` | full | "current subject" and "equivalent list" readings (Observations 3, 8). |
| 7.6 | Processor graph MUST contain `rdfa:Error` on non-conformant host markup | `documentErrorMessage`, `Host.documentErrors`, `htmlDocumentErrorsNode` | simplified | Errors arise for the tree-level well-formedness checks and the HTML+RDFa §4 conformance checks; parsing errors of the source text are outside the model. |
| 7.6 | `rdfa:Warning` when a CURIE prefix fails to be resolved | `warnCurie`, `evalSafeCurieOrCurieOrIRI`, `evalTermOrCurieOrAbsIRI`, `chk_pg` | full | Which failures count is a reading (Observation 11). |
| 7.6 | `rdfa:Warning` when a term fails to be resolved | `warnTerm`, `evalTermOrCurieOrAbsIRI`, `chk_pg` | full | Warnings are collected for every attribute value of an element, consulted or not. |
| 7.6 | Other implementation-specific messages MAY be generated | `PGClass.Info` | full |  |
| 7.6.1 | Event-based processors: callback for processor-graph triples | `Result.deliver` | full | Delivers the output triples and the processor-graph triples as events tagged `.output` and `.processor`. |
| 7.6.1 | Whole-graph processors: retrieve output, processor or both; default output | `GraphChoice`, `Result.retrieve`, `chk_pg` | full |  |
| 7.6.1 | Web service: `rdfagraph` parameter with `output`, `processor`, `both`, comma separated; default output | `parseRdfagraph`, `splitComma`, `Result.retrieveFor` | full | HTTP itself omitted. |
| 7.6.2 | Error/warning resources typed with the classes; optional `rdfa:context`; SHOULD use `dc:description`, `dc:date` | `processorGraphFrom` | full | Date is a parameter. |
| 7.7 | Processors MAY perform vocabulary expansion | `vocabExpand` | full |  |
| 8 | RDFa processing in detail (Examples 47-129) | `Examples` section 8 checks | full | Non-normative section; used for validation (see Validation). |
| 9 | Initial context: intrinsically known or loaded from documents in approved host languages or other RDF formats | `initialContextOf` (input graph) | parameter | Parsing the context document is delegated. |
| 9 | Triples of different IRIs MUST NOT be co-mingled | `initialContextOf` | full | One graph per call. |
| 9 | `rdfa:prefix` + `rdfa:uri` pairs give IRI mappings (prefix lower-cased) | `extractPrefixes` | full |  |
| 9 | `rdfa:term` + `rdfa:uri` pairs give term mappings | `extractTerms` | full |  |
| 9 | `rdfa:vocabulary` gives the default vocabulary | `extractVocab` | full |  |
| 9 | RDF serialisations MUST use these vocabulary terms | `initialContextOf` | full | Only these predicates are read. |
| 9 Note | Caching and embedding of contexts RECOMMENDED | - | omitted | Not formal. |
| 9 Note | `rdfa:uri` absolute; `rdfa:term` matches `term`; `rdfa:prefix` matches `prefix`; `rdfa:vocabulary` absolute; non-literal, non-matching, duplicate vocabulary or additional uri/term: no mapping | `extractPrefixes`, `extractTerms`, `extractVocab`, `chk_sec9` | full | "additional" read per predicate (Observation 13). |
| 10 | Vocabulary expansion is optional, after normal processing; uses vocabulary data via `rdfa:usesVocabulary` (step 2) | `processWithOptions`, `vocabExpand` | full |  |
| 10 | Examples 130-132 | `chk_ex131`, `chk_ex132` | full |  |
| 10.1 | Only if the user asks (see 10.2) | `processWithOptions`, `no_expansion_by_default` | full |  |
| 10.1 | Vocabulary graph: dereference each `rdfa:usesVocabulary` object of the base, parse, merge | `vocabularyGraph` | parameter | Dereferencing and parsing are the parameter `deref`; merge is union. |
| 10.1 | Processor capable of expansion MUST accept RDFa vocabularies, SHOULD accept RDF/XML and Turtle | `vocabularyGraph` (`deref`) | parameter |  |
| 10.1 Note | A vocabulary in RDFa is not itself expanded | `vocabularyGraph` | full | `deref` returns a graph; no expansion is applied to it. |
| 10.1 | Expansion on the merge of output and vocabulary graphs; add inferred triples; SHOULD NOT add vocabulary-only triples | `vocabExpand`, `vocabExpand_extends`, `chk_rules` | full |  |
| 10.1.1 | Entailment based on OWL 2 RDF-Based Semantics over rdf:type, rdfs:subClassOf, rdfs:subPropertyOf, owl:equivalentClass, owl:equivalentProperty | `RuleId`, `applyRule`, `ruleRound`, `closure` | simplified | Implemented by the six OWL 2 RL rules the section names; the RDF-Based Semantics itself is not modelled, so completeness with respect to it is not claimed. |
| 10.1.1 | Rules prp-spo1, prp-eqp1, prp-eqp2, cax-sco, cax-eqc1, cax-eqc2 | `applyRule`, `allRules`, `chk_rules`, `chk_ex132` | full | Rule bodies from OWL 2 Profiles §4.3 (same as the repository's `OwlProfiles.lean`). |
| 10.1.1 | Stronger regimes allowed | `vocabExpand` (`rules` argument), `schemaRules`, `strongerRules`, `chk_scm_holds` | full | The stronger regime adds the six schema rules scm-sco, scm-eqc1/2, scm-spo, scm-eqp1/2 of OWL 2 RL Table 9 over the five terms. |
| 10.2 | Not required; MUST NOT be performed by default; option `vocab_expansion` | `processWithOptions`, `no_expansion_by_default` | full |  |
| 10.2.1 | Notes to vocabulary publishers | - | omitted | Non-normative. |
| A | Datatypes CURIE, CURIEs, CURIEorIRI(s), SafeCURIE, SafeCURIEorCURIEorIRI(s), TERM, TERMorCURIEorAbsIRI(s) | `isCURIE`, `isCURIEs`, `isCURIEorIRI`, `isCURIEorIRIs`, `isSafeCURIE`, `isSafeCURIEorCURIEorIRI`, `isSafeCURIEorCURIEorIRIs`, `isTERM`, `isTERMorCURIEorAbsIRI`, `isTERMorCURIEorAbsIRIs`, `chk_appA` | full | The IRI lexical test is a parameter. |
| A.1, A.2 | XML Schema and DTD definitions | `Schema.lean`: `parseXsdPattern`, `xsPattern`, `patCURIE`, `xsCURIE`, `xsTERM`, `xsTERMorCURIEorAbsIRIs`, `dtdAccepts`, `chk_schema_a1`, `agreeCURIE` | full | The XML Schema regular expressions of A.1 are read by a regular-expression reader (classes, subtraction, `\i`, `\c`, `\s`) and the patterns pasted as written; the DTD makes every datatype `CDATA`. Differences in Observations 16, 29, 30. |
| B | RDFa vocabulary IRI `http://www.w3.org/ns/rdfa#` | `rdfaNS`, `rdfa` | full |  |
| B.1 | Term and prefix assignments (PrefixOrTermMapping, PrefixMapping, TermMapping, prefix, term, uri, vocabulary) | `vocabB1` | full | Read past the Turtle syntax errors (Observation 15). |
| B.2 | Processor graph classes and `rdfa:context` | `vocabB2`, `PGClass` | full |  |
| B.3 | `rdfa:usesVocabulary` | `vocabB3` | full |  |
| B | Integrity: processor classes under `rdfa:PGClass`; mandatory warnings are `rdfa:Warning`; used properties declared | `pgClassesUnderPGClass`, `mandatoryWarningsAreWarnings`, `usedPropertiesDeclared`, `chk_appB` | full |  |
| C-E | Changes, acknowledgements, references | - | omitted | No formal content. |
| HTML+RDFa 3.5.1 | pattern-copy rule iterated to a fixpoint | `patternCopyRound`, `patternCopy` | full | Not part of RDFa Core; added because the task brief names it. |
| HTML+RDFa 3.5.1 | pattern-clean rule | `patternClean`, `propertyCopying`, `chk_copy` | full | HTML+RDFa Examples 10/11 checked. |
| HTML+RDFa 2, 3.1 | Processing rules, host: head/body rule (`@about`/`@resource` on `head`/`body` handled as if on the parent) | `HostRules.headBody`, `step5`, `step6`, `Suite.c0263`..`c0271` | full | Observation 25. |
| HTML+RDFa 3.1 | Choice of the processing rules by media type, DOCTYPE and `@version` | `selectRuleSet`, `RuleSet`, `hostOfRuleSet`, `chk_ruleset_holds` | full | |
| HTML+RDFa 3.1 | `time` element and `@datetime` (xsd:date, time, dateTime, gYear, gYearMonth, duration) | `datetimeValue`, `propertyValue`, `datetimeDatatype`, `isDate`, `isTime`, `isDateTime`, `isDuration`, `chk_xsd_holds`, `Suite.c0272`..`c0276` | full | XSD 1.1 lexical forms transcribed in `Xsd.lean` (Observation 27). |
| HTML+RDFa 3.1 | `rdf:HTML` literals | `rdfHTML`, `serHtmlNode`, `serHtmlList` | simplified | HTML fragment serialisation of HTML5 is another specification; a serialiser for void elements and escaping stands in. Observation 26. |
| HTML+RDFa 3.1 | `@rel`/`@rev` without CURIE or term is ignored when `@property` is present | `filterRelRev`, `chk_rel_filter_holds` | full | Observation 28. |
| HTML+RDFa 3.1 | `rdfa:PrefixRedefinition` warning | `step3Warnings`, `PGClass.PrefixRedefinition`, `vocabPrefixRedefinition`, `chk_prefix_redefinition_holds` | full | The class is not in RDFa Core Appendix B (Observation 35). |
| HTML+RDFa 3.1 | `base` element sets the base | `findBase`, `htmlDocumentBase`, `chk_base_lang_holds` | full | |
| HTML+RDFa 3.1 | `@lang` and `@xml:lang` | `htmlLanguage`, `langConsistent`, `chk_base_lang_holds` | simplified | The `Content-Language` HTTP header and the HTML5 language-resolution algorithm are not modelled (Observation 34). |
| HTML+RDFa 3.1 | `xmlns:` attributes are case-insensitive in HTML | `HostRules.xmlnsCaseInsensitive`, `xmlnsMappings`, `htmlLowerAttrs` | full | |
| HTML+RDFa 3.2 | Initial context of HTML+RDFa (no terms, RDFa Core prefixes) | `htmlRdfaTerms`, `htmlHost`, `htmlRules` | full | Read from html-rdfa-1.1 context. |
| HTML+RDFa 3.3 / XHTML+RDFa 2.1 | Initial context of XHTML+RDFa 1.1: 25 link-type terms | `xhtmlRdfaTerms`, `xhtmlHost` | full | Read from the xhtml-rdfa-1.1 context document. |
| HTML+RDFa 3.4 | XML literals preserve namespaces | `xmlLiteralNs`, `chk_xml_literal_ns_holds` | simplified | See 7.5 step 11. |
| HTML+RDFa 3.5 | Property copying | `propertyCopying`, `processHtml`, `chk_copy_holds`, `Suite` | full | Applied by `processHtml` to the output (as before for the examples). |
| HTML+RDFa 4 | Conformance: `link`/`meta` content, `xmlns` attributes | `metaWithPropertyConforms`, `linkConforms`, `linkMetaFlowContent`, `xmlnsAttrConforms`, `htmlDocumentErrorsNode` | full | Returned as `rdfa:DocumentError` messages. |
| HTML+RDFa 5 | `xmlns:` back-compatibility, mapping extraction | `extractMappings`, `chk_xmlns_extraction` | full | Infoset and DOM variants on a qualified-attribute view. |
| XHTML+RDFa 3, 5.2 | Host rules of XHTML+RDFa 1.1 (head/body, base, language) | `xhtmlHost`, `htmlHost ic true` | full | Same rules as HTML+RDFa with XML name matching. |
| XHTML+RDFa 1.0 | The RDFa 1.0 processing rules | `RuleSet.xhtml1Rdfa10`, `hostOfRuleSet` | omitted | Another specification (RDFa in XHTML: Syntax and Processing, 2008); the 1.1 host stands in. |
| HTML+RDFa 2 | HTML5 parsing (insertion of implied elements, error recovery) | `parseHtml` | omitted | Another specification (HTML5 parsing); the reader accepts a well-formed subset and inserts nothing. |
| RFC 3986 5.2 | Reference resolution, `remove_dot_segments`, `merge` | `rfc3986Resolve`, `removeDotSegments`, `chk_rfc3986_examples_holds` | full | Examples of §5.4 all checked. |
| RFC 3987 2.2 | The IRI, IRI-reference, absolute-IRI grammar | `rfcIsIRIReference`, `rfcIsAbsIRI`, `chk_rfc3987_abnf_holds` | full | `rfcIsAbsIRI` uses `IRI` (with fragment), Observation 31. |
| XSD 1.1 Part 2 | Lexical forms of date, time, dateTime, duration, gYear, gYearMonth | `Xsd.lean` | full | |
| Test suite | Sample of the official RDFa 1.1 test suite (html5 documents, ASK queries) | `Suite.lean`, `SuiteDocs.lean`, `SuiteResults1-5.lean` | full | 76 cases; see Validation. |

## Validation

All checks are Boolean functions `chk_*` in `Rdfa/Examples.lean`, each proved `= true` by `decide +kernel` (theorems `chk_*_holds`), i.e. the whole processor runs inside the kernel on the example documents. The documents are written as abstract DOM trees with the RDFa attributes of the printed markup; fragments are placed in `<html prefix="..."><body>` (the prefix declares `dbp`, `dbp-owl`, `dbr`, `cal`, `bibo`, `ex`, which the examples use without declaring); the host is XML+RDFa (§4.3) with the RDFa 1.1 initial context; blank nodes are renamed to the labels of the printed output (`ren`) before comparing as sets.

- Initial context: `rdfa11Context_extracted` (the §9 extraction applied to the 98 triples of the rdfa-1.1 context document gives 46 prefixes, 3 terms, no vocabulary); `chk_sec9` (Example 136 and the §9 rejection rules); `chk_vocab_true`.
- §6 / §7.4 CURIE, IRI and term processing: `chk_ex36_38` (Examples 36-38), `chk_ex39_40` (Examples 39, 40), `chk_74_notes` (`""`, `"[]"`, `_:`, `:next`, warning), `chk_mailto_overshadow` (§6 Note), `chk_prefix_case`, `chk_terms` (Examples 41/42 term part, §7.4.3), `chk_term_syntax`, `chk_appA` (appendix A).
- §2.2: `chk_ex10` (Examples 10/11), `chk_ex12` (Example 12).
- §7.3 chaining: `chk_ex24` (Example 24), `chk_ex30` (Example 30).
- §7.4.1, §7.4.4, §7.4.5: `chk_ex35` (Example 35), `chk_ex41` (Examples 41/42), `chk_ex43` (Examples 43/44).
- §8.1 subjects: `chk_ex47` (47/48), `chk_ex49` (49/50), `chk_ex53` and `chk_ex53_trim` (53/54), `chk_ex55` (55/56), `chk_ex57` (57/58), `chk_ex59` (59/60), `chk_ex61` (61/62), `chk_ex63` (63/64), `chk_ex65` (65), `chk_ex66` (66/67), `chk_ex68` (68), `chk_ex69`, `chk_ex70`, `chk_ex71`, `chk_ex72` (69-74), `chk_ex75` (75/76), `chk_ex77` (77/78), `chk_ex79` (79), `chk_ex80` (80).
- §8.2 incomplete triples: `chk_ex70` (84-87), `chk_ex88` (88-90), `chk_ex91` (91-93), `chk_ex94` (94-100).
- §8.3 objects: `chk_ex101` (101-104), `chk_ex106` (105-107), `chk_ex108` (108/109), `chk_ex111` (111/112, with the naive serialiser), `chk_ex113` (113/114), `chk_ex115` (115/116), `chk_ex118` (118/119).
- §8.4 lists: `chk_ex124` (124/125), `chk_ex126` (126), `chk_ex127` (127/128), `chk_ex129` (129, with `ex:prop`).
- §7.6 processor graph: `chk_pg` (two mandatory warnings, typing in the processor graph, separation from the output graph, default retrieval, `rdfagraph` parsing).
- §10 vocabulary expansion: `chk_ex131` (Examples 130/131), `chk_ex132` (Example 132, also through `processWithOptions` with and without `vocab_expansion`), `chk_rules` (cax-sco, cax-eqc1/2 chained, prp-eqp2, `rdfa:VocabReferenceError`).
- Appendix B: `chk_appB` (integrity conditions).
- HTML+RDFa property copying: `chk_copy` (HTML+RDFa Examples 10/11).
- Readings: `chk_skip_vocab` (Observation 2), `chk_doc_object_lists` (Observation 1), `chk_bnode_predicate` (Observation 9).
- Structural theorems: `gen_ne_named`, `fresh_run`, `childContext_termMappings`, `childContext_parentObject`, `childContext_base` (Sequence); `mem_addNew_left`, `mem_closure`, `vocabExpand_extends`, `no_expansion_by_default` (Expansion).

- Completion pass (December 2026), new checks: `chk_xsd_holds` (XSD lexical forms), `chk_ruleset_holds` (§3.1 rule sets), `chk_prefix_redefinition_holds`, `chk_rel_filter_holds`, `chk_base_lang_holds`, `chk_xml_literal_ns_holds`, `chk_copy_holds` (in `Checks.lean`, from HTML+RDFa §3.1, §3.4, §3.5), `chk_scm_holds` (stronger regime), `chk_xml_wf_holds`, `chk_schema_holds`, `chk_agree_curie` (A.1), `chk_rfc3986_examples_holds` (all 43 examples of RFC 3986 §5.4), `chk_remove_dots_holds`, `chk_rfc3987_abnf_holds`, `chk_xmlns_extraction_holds` (HTML+RDFa §5).
- Test suite sample (hand-translated from the rdfa.info html5 test cases; documents verbatim in `SuiteDocs.lean`, expected results written as graph patterns in `Suite.lean`, one theorem per case in `SuiteResults1-5.lean`): 0001, 0006-0008, 0014, 0015, 0017, 0025, 0026, 0029-0031, 0033, 0034, 0036, 0038, 0048, 0050-0052, 0054, 0056, 0059, 0060, 0063-0069, 0072, 0074, 0075, 0083, 0084, 0089, 0091, 0093, 0099, 0104, 0106, 0107, 0110, 0126, 0134, 0140, 0174, 0175, 0177, 0181, 0186, 0188-0190, 0197, 0217-0219, 0221, 0224, 0225, 0251, 0252, 0257, 0263-0266, 0269, 0271-0276 (76 cases), plus `lit1`, `lit2`, `lit9` which show that the literal readings of Observations 1, 2 and 9 fail cases 0218, 0219, 0188 and 0140. Cases not translated: those needing a host not modelled (XML/SVG literal comparison by canonical form, `rdfa:Pattern` variants 0321-0327 beyond the one in `Checks.lean`), those that depend on HTML5 error recovery, and the remaining basic cases that repeat the rules already checked.

Examples not checked: 1-9 (no output listed), 13-23 (RDF terminology), 25-29 and 31-34 (fragments without output; the behaviour is covered by Examples 69-72 and 88), 45/46 (processor graph samples, implementation-dependent content), 51/52 (XHTML `base` element, host-specific), 110 (invalid XML), 120-123 (Turtle only). There is no official RDFa test suite run here (the rdfa.info suite is not a W3C TR document); no test-suite sample is included.

## Stated claims not proved

- §7: "the effect of following some other manner of processing must be the same as if the processing outlined here were followed" (a requirement on implementations; nothing to prove about the model).
- §6.1 (informative): "Syntactically, CURIEs are a superset of QNames"; "any IRI can be represented by such an expansion".
- §7.5 step 6 note: "final value of the current object resource will either be null ... or a full IRI or bnode" holds by the type `Option Resource`; the "full IRI" part depends on the resolver parameter and is not proved.
- §10.1.1: that the six rules realise "the minimum useful level" of the OWL 2 RDF-Based Semantics on individuals (soundness/completeness with respect to the RDF-Based Semantics) is not proved; the fixpoint loop's fuel bound (`defaultFuel`) is argued in a comment, not proved.
- §10.2 Note: "processors are free to use any process which obtains equivalent results" (no statement to prove).
- HTML+RDFa §3.5.1 Note: termination of pattern-copy without the "no unique triples" check (the model always stops by fuel or by reaching a fixpoint).

## Observations

None of these is in the earlier audit (RDFa was not audited before). Numbers 1, 2 and 14 are rated as possible specification defects; the rest are ambiguities, choices or editorial slips.

1. **Document object start drops document-level lists (possible defect).** §7.5: "Processing begins by applying the processing rules below to the document object, in the context of this initial evaluation context." The document object has no attributes, so step 13 gives the root element a parent object equal to the base; step 8 then never creates a new list mapping for the root (its new subject, the base, equals the parent object), and step 14 never finds a list "originally instantiated" on any element whose subject is the document. A list about the document itself, e.g. `<span rel="ex:prop" inlist="">` in the body, produces no triple. Starting at the root element with parent object null gives `<> ex:prop rdf:nil`. Choice: literal reading by default, the other as `Options.startAtDocumentObject := false`; `chk_doc_object_lists` shows both. New.
2. **Skipped elements drop `@vocab` (possible defect).** §7.5 step 13: "If the skip element flag is 'true' then the new evaluation context is a copy of the current context that was passed in to this level of processing, with the language and list of IRI mappings values replaced with the local values". The local default vocabulary set in step 2 is not among them. An element carrying only `@vocab` (no subject, no predicate) is skipped (step 5), so its `@vocab` never reaches its children. HTML+RDFa Examples 7, 8 and 10 put `vocab="http://schema.org/"` on such a `div`; read literally their terms (`Person`, `name`, ...) are unresolved and only `rdfa:usesVocabulary` is produced (`chk_skip_vocab`). Choice: literal by default, `Options.skipKeepsLocalVocab := true` as the alternative (used for `chk_copy`). New.
3. "current subject" (§7.5 step 14: "subject: current subject") is not one of the values defined in §7.2. Read as new subject if non-null, else parent subject, following §8.1.1 ("the current subject which may be either new subject or parent subject"). New.
4. "by using the resource from @about, if present" (steps 5, 6) when the attribute is present but evaluates to nothing (e.g. `about="[bad:x]"`). Choice: the rule does not match and the next one applies; conditions of the form "if @typeof is present and @about is not" test attribute presence. Step 5's "otherwise, if no resource is provided by a resource attribute" supports this. New.
5. Step 2: "The value of @vocab is used to generate a triple ... object: value from @vocab". Not said whether the triple is generated for an empty `@vocab`, nor whether the object is the raw value or the resolved IRI. Choice: only for a non-empty value, object resolved against the base. New.
6. Step 11: "Additionally, if there is a value for current language then the value of the plain literal should include this language information" sits after the last bullet ("otherwise as a plain literal") but Example 106 needs it for the `@content` case. Choice: the language is attached to every plain literal of step 11, including `datatype=""`. New.
7. Two lines of §7.2/§7.5 are commented out in the source: the recurse flag (so XML literal content is still processed for RDFa, the RDFa 1.1 behaviour) and "the term mappings is set to the value of the local term mappings" in step 13 (term mappings are therefore inherited unchanged, consistent with the step 1 note). Not an inconsistency, but the published HTML keeps orphan `-->` fragments in two places. New (editorial).
8. Step 14: "if the equivalent list does not exist in the evaluation context". Read as: the same list object is associated with the same IRI in the context's list mapping (identity, since §7.5 step 1 says list mappings are references). Comparing by IRI only would suppress a list when an ancestor has a different list for the same predicate. New.
9. A CURIE that names a blank node (`rel="_:p"`) yields a blank node predicate; no step of §7.5 drops it, although RDF 1.1 does not allow blank node predicates (`chk_bnode_predicate`). The model keeps it (generalised triples). New.
10. `@datatype` whose value evaluates to a blank node (`datatype="_:d"`): not covered. Choice: treated as "an empty value", giving a plain literal. New.
11. §7.6: "A rdfa:Warning MUST be generated when a CURIE prefix fails to be resolved." In SafeCURIEorCURIEorIRI and TERMorCURIEorAbsIRI positions, `p:x` with no mapping for `p` is not an error but is "processed as an IRI" / used as an absolute IRI. Choice: warn only when the value is then ignored (safe CURIE, or a TERMorCURIEorAbsIRI value that is not absolute). New.
12. The `curie` production is ambiguous: an RFC 3987 `ipath-rootless` may contain `:`, so `http://x` is lexically a CURIE without prefix (the informative pattern of A.1 agrees). The semantic rules disambiguate ("if there is no in-scope mapping for prefix, then the value is not a CURIE"). Choice: prefer the prefixed reading when the text before the first colon is empty or an NCName and the rest is a reference. New.
13. §9: "if there are additional rdfa:uri or rdfa:term predicates sharing the same subject ... MUST NOT create the associated mapping". Unclear whether a subject carrying both `rdfa:prefix` and `rdfa:term` (with one `rdfa:uri`) defines both mappings. Choice: more than one `rdfa:uri` blocks both, more than one `rdfa:term` blocks both, and each `rdfa:prefix` value gives a mapping. New.
14. **`rdfa:vocabulary` value (possible defect).** B.1: rdfa:vocabulary "Defines an IRI to be used as a default vocabulary; the value is can be any string; for documentation purposes it is advised to use the string 'true' or 'True'." §9: "The object literal for the rdfa:vocabulary predicate MUST be an absolute IRI" and it becomes the default vocabulary. The value "true" advised by B.1 is rejected by §9 (`chk_vocab_true`), and an IRI-valued vocabulary contradicts "any string". New.
15. B.1/B.2 Turtle is not valid Turtle: `rdfa:PrefixMapping dc:description "The class for prefix mappings." . rdfs:subClassOf rdfa:PrefixOrTermMapping .` (stray full stop, same for TermMapping), and B.2 uses the prefix `dcterms:` without declaring it. B.1 describes prefix and term values as "supposed to be a NMTOKEN", whereas §9 requires the `prefix` (NCName) and `term` productions. The model encodes the evident intent. New (editorial).
16. Appendix A vs §7.4 and A.1: A says "TERMorCURIEorAbsIRI: A TERM or a CURIEorIRI" (which includes relative IRIs), §7.4 and the A.1 schema say absolute IRI; in A.1 `TERMorCURIEorAbsIRIs` has `itemType="xh11d:SafeCURIEorCURIEorAbsIRI"`, a type that is not defined. The model follows §7.4. New.
17. Examples that disagree with the rules: Example 11 omits the `rdfa:usesVocabulary` triple that step 2 generates (Example 131 shows it); Example 54 prints the `cal:summary` literal trimmed, while §4.1 requires white space to be preserved (`chk_ex53_trim`); Example 67 omits the `_:b rdf:type schema:Country` triple of step 7; Example 52 has `http://www.example.org//jo/blog#bbq` (double slash); Examples 67 and 93 have a stray `">` inside IRIs; Example 121 lacks a `>`; Example 129 uses the bare term `prop`, which is not in the initial context and would be ignored. Example 123's missing quote is in the errata. New except the erratum.
18. "property copying rdfa:Pattern" is not part of RDFa Core 1.1; it is HTML+RDFa 1.1 §3.5. It is translated separately and marked so. Its pattern-clean rule removes `?subject rdf:type rdfa:Pattern`, i.e. the type triple that pattern-copy itself copied onto the copying subject; translated literally. New.
19. §4.3: "The base can be set using the @xml:base attribute", but no step of §7.5 changes the base (step 13: "the base is set to the base value of the current evaluation context"). Modelled as a host hook applied on entering an element. New.
20. §10.1 is marked "This section is non-normative" yet contains "An RDFa processor capable of vocabulary expansion MUST accept an RDF graph serialized in RDFa"; §10.1.1 (normative by numbering) refers to "the formal definition" in OWL 2 RDF-Based Semantics while practice is the six RL rules. New.
21. Step 4 gives no rule for an ill-formed language tag. Choice: the host's tag check is a parameter and an ill-formed tag leaves the language unchanged. New.
22. Steps 5/6 branch on attribute presence ("contains no @rel or @rev attribute"), but §7.4 says an attribute whose values are all ignored "MUST be treated as if it were empty", and step 10 asks whether "there are predicates present". Choice: branch on presence; step 10 requires at least one evaluated predicate. New.
23. §7.5 initial context: "the term mappings is set to null (or a list ...)" while §7.2 calls it "a list of terms"; null is taken as the empty list. New (editorial).
24. §5.2 says leading and trailing white space MUST be ignored only for lists of tokens; single-valued attributes (`@about`, `@resource`, `@datatype`, `@vocab`) are used as written. New.
25. HTML+RDFa §3.1 head/body rule: "if the element is head or body, a missing @about/@resource/... is replaced by the parent object". The model applies it in steps 5 and 6 and leaves the skip flag unset, so only `@typeof` on `head`/`body` is affected (Suite 0066). New.
26. **`rdf:HTML` ordering (possible defect).** HTML+RDFa says `rdf:HTML` handling comes "immediately after sub-step 2" of step 11, but RDFa Core's sub-step 1 (typed literal by `@datatype`) already applies when `@datatype="rdf:HTML"`; read literally the typed-literal case wins and the HTML serialisation is never used. The model checks `rdf:HTML` first. New.
27. `@datetime` and the `time` element: the datetime case is placed before the resource case of step 11; the lexical-form tests follow XSD 1.1 (24:00:00 allowed, leap days checked). The text does not state the order against the `@content` case; `@content` wins in the model. New.
28. The `rel`/`rev` filter ("non-CURIE and non-URI" values are removed when `@property` is present) does not say whether terms of the initial context count as CURIE-like; the model keeps tokens that are terms, CURIEs or absolute IRIs. New.
29. Appendix A.1 `CURIE` has `minLength 1` while the grammar of §6 and the informative pattern accept the empty string (`:` aside, `curie ::= [[prefix] ':'] reference` with an empty `ipath-empty`): the schema rejects `""` where `isCURIE` accepts it (`chk_schema_holds`). New (editorial).
30. **A.1 `TERM` is empty of `/` (possible defect).** `TERM` has base `xs:Name` and the pattern `[\i-[:]][/\c-[:]]*`; `xs:Name` has no `/`, so no value containing `/` is valid although the pattern and §7.4.3 ("terms may contain a `/`") allow it (`xsTERM` rejects `a/b`, `xsPattern patTERM` accepts it). Also A.1 `TERMorCURIEorAbsIRIs` names an undefined item type (Observation 16). New.
31. `AbsIRI`: A.1's pattern and the model's `rfcIsAbsIRI` follow the RFC 3987 `IRI` production, which allows a fragment, not `absolute-IRI`; the text says "absolute IRI". New.
32. HTML+RDFa Examples 4 and 6 print the XML literal with attributes in source order and an empty element in `<x></x>` form, which Exclusive Canonicalization does not give; Example 6 omits the text "The User". The model's serialiser (sorted attributes, declarations for the used prefixes on top-level elements) matches neither print exactly. New.
33. The official test suite contradicts the literal readings of Observations 1, 2 and 9: cases 0218-0225 (lists), 0188 (`@vocab`) and 0140 (blank node predicate) are expected to pass only with `Options.official`; failure at the literal defaults is checked for 0218, 0219, 0188 and 0140. The review rated these UNIFORM-REPAIR (all tested implementations differ from the text), which matches. The default options stay literal. Possible specification defects, as before.
34. HTML+RDFa §3.1 on language refers to the HTML5 algorithm for the language of an element, which includes the `Content-Language` header; the model uses `@lang`/`@xml:lang` only. New.
35. `rdfa:PrefixRedefinition` (HTML+RDFa §3.1) is a class of the live RDFa vocabulary but not of RDFa Core Appendix B; the model adds it as a subclass of `rdfa:Warning` (`vocabPrefixRedefinition`). New.

## Completion pass (December 2026)

- Corrections from the review report: none to the Lean. The review (24 observations) marked every observation CONFIRMED-NARROW, none refuted, so no "Review: refuted" annotation was needed; it found the Lean faithful to the literal text. Declaration names are unchanged (new fields `Host.rules`, `Host.isIRI`, `Options.dropBlankPredicates` and constructors `PGClass.PrefixRedefinition`, `RuleId.scm*` were added with defaults that keep the old behaviour; the 70 old theorems still hold).
- Rows moved to full: §6 valid IRI, §6 `reference`, §7.4 RFC 3987 resolution, §7.6.1 event-based delivery, §10.1.1 stronger regimes, A.1/A.2. Rows added (22): HTML+RDFa, XHTML+RDFa, RFC 3986/3987, XSD lexical forms, the test suite. Two rows moved from parameter to simplified (§4.3 well-formedness, §7.5 step 11 XML literal).
- Still simplified or omitted, with reasons: the XML literal (Exclusive C14N is another specification), `rdf:HTML` (HTML5 fragment serialisation), `@lang` (Content-Language, HTML5), attribute namespaces and `@xml:base` (the abstract tree has no namespace-qualified attributes and the Sequence never changes the base), §4.3 well-formedness (tree level only), §7.6 parse errors, §10.1.1 (OWL 2 RDF-Based Semantics not modelled), the RDFa 1.0 rules and HTML5 parsing (other specifications), informative sections. Parameters that stay: initial context documents, vocabulary dereferencing and the Host initial context field.
- New observations 25 to 35; possible specification defects: 26, 30, 33.
