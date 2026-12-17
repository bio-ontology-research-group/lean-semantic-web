# Gleaning Resource Descriptions from Dialects of Languages (GRDDL): Lean translation coverage

## Documents

- Gleaning Resource Descriptions from Dialects of Languages (GRDDL), W3C Recommendation 11 September 2007, http://www.w3.org/TR/2007/REC-grddl-20070911/ (fetched from https://www.w3.org/TR/grddl/; editor Dan Connolly). Saved: `$DATA/semweb-audit-scratch/full/grddl/src/grddl.html` (text copy `grddl.txt`).
- GRDDL Test Cases, W3C Recommendation 11 September 2007, http://www.w3.org/TR/2007/REC-grddl-tests-20070911/ (fetched from https://www.w3.org/TR/grddl-tests/; editor Chimezie Ogbuji). Saved: `.../src/grddl-tests.html` (text copy `grddl-tests.txt`).
- Errata page linked from the Recommendation, https://www.w3.org/2001/sw/grddl-wg/grddl-errata (revision 1.2, 3 November 2007). Saved: `.../src/errata.html`. One entry: misspelled and duplicated words; no formal content, nothing to change in the model.
- Test material used by the checks (inputs, expected outputs, namespace and profile documents, stylesheets), fetched from `https://www.w3.org/2001/sw/grddl-wg/td/`. Saved under `.../src/tests/` (30 files). These are today's served copies; Observation 8 notes where they differ from the 2007 outputs.
- Lean files: `LeanSemanticWeb/Specs/Grddl.lean` (umbrella) and `LeanSemanticWeb/Specs/Grddl/{Basic,Discovery,Rules,Agent,Complete,TestKit,Props,SpecExamples,Tests}.lean`, namespace `LeanSemanticWeb.Specs.Grddl`. The module imports no other `LeanSemanticWeb` module: RDF terms and graphs, merge, and a small XPath data model are defined locally. There is no earlier fragment module or audit report for GRDDL, so every observation below is new.

## Summary

- Inventory: 92 items, of which 57 full, 16 simplified, 7 parameter, 1 omitted, 11 informative. One row per normative assertion (the document marks 11 with an `assertion` class and an id), one row per other definition, piece of advice with checkable content, vocabulary term and appendix rule, plus rows for the test-case document.
- Lean: 2687 lines in 10 files; 94 theorems (no `example` declarations), of which 50 are `decide` / `decide +kernel` checks (document examples, test cases, vocabulary data) and the rest proofs. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`; every theorem depends at most on `propext`, `Classical.choice`, `Quot.sound`.
- How the translation is organised: the discovery rules of Sections 2 and 4 are executable functions over the XPath model (`Discovery`); "GRDDL transformation of N" and "GRDDL result of IR" are one mutual inductive definition with one constructor per rule (`Rules.IsTx`, `Rules.IsResult`); the agent of Section 7 is a total function with bounded recursion through namespace and profile documents, proved sound against those rules (`agentResults_sound`, `agentMerged_sound`). Monotonicity (`IsResult.mono`): retrieving more representations, or running a less restricted XSLT processor, never loses a result; so a sandbox (Section 8) only removes results (`secure_results_sound`).
- The three most important limits, in plain words: (1) everything the document hands to other specifications is a parameter: fetching documents over HTTP with content negotiation, the RDF/XML parser, the XSLT processor, other transformation mechanisms, IRI resolution. The checks use small stand-ins for these (`TestKit`), so they test discovery, base IRIs and merging, not XSLT or RDF/XML. (2) Recursion through namespace and profile documents is cut off after a fixed number of levels; the agent is proved sound, and complete up to merge at some finite depth (`isResult_iff_reach`). (3) Of the 76 test cases, 29 are checked, most with their inputs cut down to the GRDDL markup. The rest (microformats, RDFa, embedded-RDF library tests, XInclude, deep recursion, language negotiation) need a real XSLT processor or are not reached. The security considerations are reduced to an on/off table of operations plus step and memory limits.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Data and documents, resource descriptions (motivation) | - | informative | Non-normative prose and examples. |
| 1 | IRIs: "formal rules use the relevant terms precisely" | `IRI` | full | IRIs and IRI references are strings; the distinction is kept in the resolver's argument order. |
| 1 | Faithful renditions (author's and namespace/profile creator's statement) | - | informative | States what the author or namespace creator asserts by naming a transformation; no MUST/SHOULD and no checkable condition. |
| 2 | General form: root element carries `grddl:transformation`, value an IRI reference or list | `grddlTransformationAttr`, `attrTransformations` | full |  |
| 2 | `#rule_GRDDL_transformation` (XPath `/*/@*[...]`, tokens, absolute form w.r.t. base IRI of E) | `attrTransformations`, `IsTx.attr` | full | Resolution is the `Resolver` parameter. |
| 2 | `#stok` space-separated tokens (#x9, #xA, #xD, #x20) | `isWs`, `tokensAux`, `spaceTokens`, `spaceTokens_spec` | full | Non-empty and whitespace-free proved; maximality is by construction (not stated as a theorem). |
| 2 | Base IRI of element E ([RFC3987], [XMLBASE]) | `xmlBaseStep`, `Doc.rootBase`, `walk` | full | `xml:base` on every element; resolution is a parameter. |
| 2 | "The base IRI for interpretting relative IRI references in a serialization of a graph produced by a GRDDL transformation is the base IRI of the source document" | `tpApply` (parses with `R.rootBase`) | full | Checked by `test_xmlbase1..4`, `sec2_titleauthor_result`, `test_sq2`. |
| 2 | Transformation property: "a function from XPath document nodes to RDF/XML documents, and hence to RDF graphs" | `TPId`, `tpApply` | full |  |
| 2 | `#rule_result` | `IsResult.result` | full |  |
| 2 | `#rule_merge` (merge of [RDF-MT]) | `merge`, `mergeAll`, `IsResult.merge`, `isResult_mergeAll`, `merge_ground` | full | Blank nodes standardised apart by shifting. |
| 2 | Mechanical rules (informative SPARQL patterns, Mechanical Rules appendix) | - | informative | Informative; read to settle Observations 1 to 3. The linked appendix document was not fetched. |
| 2 | Example `titleauthor.html` and `glean_title.xsl` | `SpecExamples.sec2_titleauthor_*` | full | The `getAuthor.xsl` output is not given by the document, so the merged result is not checked. |
| 3 | Namespace document: "Any resource available for retrieval from a namespace URI" | `Web.reps` | parameter | Retrieval (including dropping a fragment, Observation 10) is part of the parameter. |
| 3 | Associating a transformation with a dialect via `grddl:namespaceTransformation` in a GRDDL result of the namespace document | `IsTx.nstx` | full |  |
| 3 | Agents should not retrieve well-known namespace documents on every reference; keep a cache | `Cache`, `Web.withCache` | simplified | A cache of representations; when and how often to refresh is not modelled. |
| 3 | Agents should keep the cache up to date and let users configure or disable it | `Cache.UpToDate`, `withCache_upToDate`, `Cache.disabled`, `withCache_disabled` | simplified | Up to date means "agrees with the Web"; proved to change no result. |
| 3 | `#rule_nstx` | `IsTx.nstx`, `nsTransformationP` | full |  |
| 3 | `#rule_rdfxbase` | `IsResult.rdfxbase` | full | Parsed with the document's own base (Observation 12). |
| 3 | Conforming RDF/XML document ([RDFX]) | `Web.rdfParse` | parameter | `none` = not conforming. |
| 3 | "Other means" of identifying RDF/XML: root `rdf:RDF` | `Doc.HasRdfRoot`, `Rep.IsRdfXml` | full | Checked by `test_grddlonrdf_xmlmediatype`. |
| 3 | Example: P3Q namespace document | `SpecExamples.sec3_p3q` | full |  |
| 3 | Example: XML Schema namespace document with embedded RDF | `SpecExamples.poSchema`, `sec7_po_namespace_result` | full | Together with the Section 7 trace. |
| 4 | GRDDL metadata profile `http://www.w3.org/2003/g/data-view` | `dataViewProfile`, `hasGrddlProfile` | full |  |
| 4 | General form: `profile` on `head`, `rel="transformation"` on `link` / `a`, `href` an IRI reference | `profileNames`, `tlrelHref`, `tlrelTransformations` | full |  |
| 4 | Example: Dublin Core META transformation | `SpecExamples.sec4_dc_transformation`, `sec4_dc_result` | full | Document location made up (the document gives none). |
| 4 | Multiple transformations in XHTML need several elements | `SpecExamples.sec4_multiple`, `sec4_multiple_needs_profile` | full |  |
| 4 | `#rule_tlrel` | `tlrelTransformations`, `IsTx.tlrel`, `Props.tlrel_needs_profile`, `Props.tlrel_nonXhtml` | full | XHTML namespace required and case-sensitive match (Observations 2, 4). |
| 4 | Base IRI of an element in XHTML (`base` element, retrieval URI, `htmlbase1`) | `Doc.htmlBaseHref`, `Doc.contentBase` | simplified | First `base` child of `head` only; its `href` is resolved against the entity base; `xml:base` still applies on top. |
| 4 | `#rule_metadata_profile_name` | `profileNames`, `Doc.heads`, `Doc.IsXhtml`, `Props.profileNames_nonXhtml` | full | Base IRI of `head` includes the `base` element (Observation 3). |
| 5 | Profile documents: mark the profile transformation with a link of type `profileTransformation` | `relHrefs`, `TestKit.gleanProfile` | simplified | Descriptive; the normative rule is in terms of GRDDL results. The `glean-profile` library transformation is a stand-in. |
| 5 | `#rule_profiletrans` | `IsTx.profiletrans`, `profileTransformationP` | full |  |
| 6 | Transformation property is a function that "need not be total" | `tpApply : ... → Option Graph`, `tp_functional` | full |  |
| 6 | Preferred formats (XSLT 1, XSLT 2, XQuery, other languages) | - | informative | Advice to developers; no formal content. |
| 6 | `#rule_txprop` | `tpApply` (`xsltRep`), `rule_txprop` | full | XSLT is the `Web.xslt` parameter. |
| 6 | XSLT 1.0 processing ([XSLT1]) | `Web.xslt` | parameter |  |
| 6 | Other, unspecified mechanisms (e.g. `text/rdf+n3` output, non-XSLT transforms) | `Web.other`, `TPId.other` | parameter |  |
| 6 | XPath data model not fully determined; silence on XInclude, validation, signatures, decryption | `Web.reps` (several data models per resource) | parameter | XInclude tests not reached. |
| 6 | Author advice: namespace declarations, entity references, standalone validity | - | informative | Advice with no effect on the rules. |
| 6 | XProc mention | - | informative | Informative. |
| 7 | Definition: "A GRDDL-aware agent is a software module that computes GRDDL results of information resources" | `GrddlAwareAgent`, `GrddlAwareAgent.Sound`, `agent_isSound` | full | Correctness read as soundness. |
| 7 | Agent step 1: find transformations via the attribute | `agentTxsWith` (`useAttr`), `agentTxsWith_direct` | full |  |
| 7 | Agent step 1: via HTML links when the GRDDL profile is present | `agentTxsWith` (`useTlrel`), `agentTxsWith_direct` | full |  |
| 7 | Agent step 1: via any available namespace document | `agentTxsWith` (`useNs`), `Complete.IsTx.complete`, `isResult_iff_reach` | full | Recursion depth is the fuel `n`; completeness is proved: every transformation and result of the rules is found at some depth (up to merge), and everything found is sound. |
| 7 | Agent step 1: via any XHTML profiles | `agentTxsWith` (`useProfiles`), `Complete.IsTx.complete`, `isResult_iff_reach` | full | As for namespace documents: finite fuel suffices for every derivation of `#rule_profiletrans`. |
| 7 | Agent step 2: selectively apply transformations (capabilities, security policy, user) | `Policy.select`, `agentResultsWith` | full | Selection is an arbitrary predicate. |
| 7 | Agent step 3: merge the results | `agentMerged`, `agentMerged_sound` | full |  |
| 7 | "Subject to security considerations below and local policy as expressed in its configuration" | `Policy`, `Web.secure` | simplified | Configuration is the switches in `Policy`. |
| 7 | Recursive discovery; "Loops ... should be detected in order to avoid infinite recursion" | `agentResults`, `Policy.loopCheck`, `Policy.follow`, `Complete.agentResults_vis`, `isResult_iff_reach` | full | Discovery is recursive (completeness at some finite depth); the loop check (default on) does not revisit a document under computation, and switching it off changes only which results appear (Observation 11). |
| 7 | Example: protocol trace for `po-doc.xml` | `SpecExamples.sec7_po_*` | simplified | Discovery chain and result checked; HTTP headers, `Accept`, conditional GET and `304` are not modelled (the cached XML Schema document is a fixed representation). |
| 8 | Do not pass transformations to off-the-shelf interpreters | `Web.Guarded`, `Web.secure_guarded`, `Web.Guarded.sound` | full | A guarded agent runs only the sandboxed XSLT processor for a safe sandbox; what it computes is a result of the unguarded Web. |
| 8 | Dangerous URL operations: disable, or run with untrusted privileges, outside the reach of the language, with no way to re-enable | `Sandbox`, `Sandbox.Safe`, `Privilege`, `Complete.sandboxed_only_enabled` | full | The set of enabled operations is the sandbox's, fixed outside the transformation: a run happens only when every operation it uses is enabled (`sandboxed_only_enabled`), so it cannot re-enable one. |
| 8 | List of dangerous XSLT operations; `xsl:include` / `xsl:import` processed beforehand | `XsltOp`, `XsltOp.Dangerous`, `Sandbox.includesPreprocessed` | full |  |
| 8 | Facilities for running other programming languages; vendor extensions | `XsltOp.foreignCode`, `XsltOp.extension`, `Sandbox.Safe` | simplified | Protection read as "disabled". |
| 8 | Abort after a reasonable time; limit resource use | `Sandbox.stepLimit`, `memoryLimit`, `XsltCost`, `sandboxed`, `sandboxed_timeout` | simplified | The cost of a run is a parameter. |
| 8 | Security restrictions and the results (implicit: a restricted agent still computes GRDDL results) | `Web.secure_extends`, `secure_results_sound` | full |  |
| 8 | Interpreter bugs | - | informative | "No specific action is advised": the sentence states no requirement. |
| 9 | `data-view` is a metadata profile; `transformation` is the one link relation | `dataViewProfile`, `VTerm.isLinkRelation` | full |  |
| 9 | `transformation` (domain RootNode, range Transformation) | `VTerm.transformation`, `vocab_ranges`, `vocab_iris` | full |  |
| 9 | `namespaceTransformation` (range Transformation) | `VTerm.namespaceTransformation` | full |  |
| 9 | `profileTransformation` (range Transformation) | `VTerm.profileTransformation` | full |  |
| 9 | `result` (domain InformationResource, range RDFGraph) | `VTerm.result`, `IsResult` | full |  |
| 9 | `transformationProperty` (domain Transformation, range TransformationProperty; marked owl:FunctionalProperty) | `VTerm.transformationProperty`, `VTerm.kind` | full | Observation 5. |
| 9 | `Transformation` (subclass of InformationResource; at least one transformationProperty) | `VTerm.Transformation`, `tx_has_tp` | simplified | "At least one" holds trivially in the model (`TPId.other`). |
| 9 | `TransformationProperty` (subclass of owl:FunctionalProperty) | `VTerm.TransformationProperty`, `tp_functional` | full |  |
| 9 | `RootNode` ([XPATH] 5.1) | `VTerm.RootNode`, `Doc` | full |  |
| 9 | `RDFGraph` ([RDFC04]) | `VTerm.RDFGraph`, `Graph` | full |  |
| 9 | `InformationResource` ([WEBARCH]) | `VTerm.InformationResource`, `Web.reps` | parameter | Identified by IRI; its representations are the parameter. |
| 9 | The namespace document has no `profileTransformation` triples | `vocabGraph`, `vocab_no_profileTransformation` | full | Checked on the excerpt the document gives, not on the live namespace document. |
| 9 | Only explicit `namespaceTransformation` / `profileTransformation` triples satisfy the rules | `IsTx.nstx`, `IsTx.profiletrans` (membership in G), `objectsOf` | full | No RDFS/OWL entailment anywhere. |
| 10 | RFC 3986 / RFC 3987 resolution | `Resolver`, `Resolver.FixesAbsolute` | parameter |  |
| 10 | [RDFC04], [RDF-MT] graphs and merge | `Term`, `Triple`, `Graph`, `merge`, `Iso` | full | Literals: plain with language tag, typed. |
| 10 | [XPATH] data model | `Node`, `Doc`, `Attr`, `QName` | simplified | Elements, attributes, text; no comments, processing instructions or namespace nodes (no rule reads them). |
| 10 | [HTML4], [XHTML] | `isXhtml`, `Doc.IsXhtml`, `Doc.htmlBaseHref` | simplified | Only the elements and attributes the rules mention. |
| App. A | Styling (`xml-stylesheet`) versus data extraction | - | informative | Informative; GRDDL ignores `xml-stylesheet`. |
| App. B | Base IRI layering RFC 3986 5.1.1 to 5.1.4 | `DocEntity`, `DocEntity.base`, `Doc.contentBase`, `Doc.rootBase` | full |  |
| App. B | Redirects: "the last URI used ... is the base URI" | `DocEntity.base` (`getLast?`), `Props.base_redirect`, `test_xmlbase4` | full |  |
| App. B | XHTML family: `base` element per 5.1.1 | `Doc.contentBase`, `test_htmlbase1`, `test_htmlbase3` | full |  |
| App. B | Other XML: `xml:base` on the root sets the document base; on a descendant only it does not | `Doc.rootBase`, `Props.base_root_xmlbase`, `Props.base_descendant_xmlbase_ignored` | full |  |
| App. B | Processing pipeline: the given IRI I is the base when nothing else applies (5.1.4) | `DocEntity.appDefault`, `Props.base_default` | full |  |
| App. B | Agents may treat an application-default base as an error | `DocEntity.baseStrict` | full | The agent itself uses `base` (non-strict); `baseStrict` is offered but not wired into `Web`. |
| App. B | Responsibilities of document authors (include a base; results for every URI of a redirected profile / namespace document) | - | informative | Advice to authors. |
| App. B | Responsibilities of transformation authors (relative output, `xml:base` handling, GRDDL library module) | - | omitted | Transformation behaviour is the `Web.xslt` parameter. |
| Tests | Manifest, test driver, EARL reporting, protocol tracing, transform library | - | informative | Describes test tooling; the requirements on agents are the rows for the test cases and the local-policy rows. |
| Tests | Local policies and conformance: agent applies all transformations, supports XSLT 1.0 | `Policy` default `{}` | simplified | The checks use the permissive default policy. |
| Tests | Faithful infosets: output at least one of the alternative results (`xinclude` / `noxinclude`) | `Web.reps` (several data models) | simplified | Supported by the model; the XInclude tests are not reached. |
| Tests | Multiple representations: the maximal result is the merge of all results | `test_multipleRepresentations`, `multi_extends`, `IsResult.mono` | full | Inputs reduced to the GRDDL markup. |
| Tests | Maximal result when one representation has several mechanisms | `agentMerged`, `test_grddlonrdf`, `test_two_transforms` | full |  |
| Tests | Normative and primer test cases (68) | `Tests.*`, `SpecExamples.sec2_*` | simplified | 24 checked (list under Validation); the other 44 omitted: not reached (they need a real XSLT processor or larger inputs). |
| Tests | Informative tests `atomttl1`, `unknown-media-type`, `error1` | `test_unknown_media_type` | simplified | Only `unknown-media-type` checked (Observation 9). |
| Tests | Security tests `security1..4`, `security6` | `securityTestOps`, `security_tests_refused`, `security_tests_dangerous` | simplified | Each test reduced to the operations it uses. |
| Tests | Appendix A test coverage (rule to test mapping) | - | informative | Index mapping rules to tests; states no requirement. |

## Validation

Spec examples (`SpecExamples`): Section 2 `titleauthor.html`: tokens, both transformation IRIs, the `glean_title.xsl` result with `rdf:about=""` resolved against the source document (`sec2_titleauthor_tokens`, `sec2_titleauthor_transformations`, `sec2_titleauthor_result`). Section 3 P3Q (`sec3_p3q`). Sections 3 and 7, the purchase order with its XML Schema namespace document: no explicit markup, the namespace document's result naming `http://www.w3.org/2003/g/grokPO.xsl`, the single transformation found, the final graph, and that one recursion level is not enough (`sec7_po_no_markup`, `sec7_po_namespace_result`, `sec7_po_transformations`, `sec7_po_agent`, `sec7_po_result`, `sec7_po_agent_shallow`). Section 4 Dublin Core and multiple transformations (`sec4_dc_transformation`, `sec4_dc_result`, `sec4_multiple`, `sec4_multiple_needs_profile`).

Test cases (`Tests`; 29 of 76; expected graphs from the saved output files, read with the input document as base, compared up to blank-node renaming): `title_author` (as the Section 2 example), `xmlWithGrddlAttribute` (discovery only), `inline`, `spaces-in-rel`, `xhtmlWithMoreThanOneProfile` (discovery only), `xhtmlWithGrddlEnabledProfileAndADisabledInBodyTransform`, `two-transforms`, `sq2`, `loopx1`, `loopx2`, `loopx3`, `loopx` (the last two with `one` for `one.xsl`, Observation 7), `grddlonrdf`, `grddlonrdf-xmlmediatype`, `multipleRepresentations`, `multipleRepresentations2`, `multipleRepresentations3` (inputs reduced to the GRDDL markup), `xmlbase1` to `xmlbase4`, `htmlbase1`, `htmlbase3`, `unknown-media-type` (the model's answer, which differs from the test's), `security1` to `security4`, `security6` (operations only). Transformations are hand-translated stand-ins for the saved stylesheets (`TestKit`): `embeddedRDF.xsl`, `simpleTransform.xsl`, `foaf2con.xsl`, `glean-profile` (reduced), and the literal-output stylesheets `loopx.xsl`, `loopy.xsl`, `one`, `two`, `sq1t.xsl`, `whichdir.xsl` (both directories).

Structural facts (`Rules`, `Agent`, `Props`): soundness of the agent at every depth and policy, and of its merged output; monotonicity of the rules in the representations and the XSLT processor; a sandbox only removes results; an up-to-date or disabled cache changes nothing; transformation properties are functional; no representation, no result; the discovery rules apply only where the document says (XHTML only, GRDDL profile needed, root attribute only); the count of transformations equals the count of tokens.

## Stated claims not proved

- `#stok` "maximal": the scanner produces maximal runs by construction, but only "non-empty" and "free of the four whitespace characters" are proved.
- "Each Transformation has at least one transformationProperty that is a TransformationProperty": holds in the model only because every IRI has the `other` property, which may be defined nowhere.
- Faithful rendition (Sections 1 and 6), and that XSLT "has some good safety characteristics": not formal.
- Section 8: that the listed measures make execution safe: not modelled.
- Test-case document: that the normative tests not checked here give their expected outputs under the model (44 normative and primer tests not reached).

## Observations

1. Section 4, mechanical rule for `#rule_tlrel`: `.//*[namespace-uri()="http://www.w3.org/1999/xhtml" and (local-name() = "a" or local-name() = "link")` lacks the closing `]` of the predicate. Choice: read as intended. Rating: narrow (informative mechanical rule).
2. Section 4, `#rule_tlrel`: "for each a and link descendant element E whose rel attribute ..." does not say the elements must be in the XHTML namespace; the mechanical rule requires `namespace-uri()="http://www.w3.org/1999/xhtml"`. Choice: XHTML namespace required (`tlrelHref`). Rating: narrow (ambiguity).
3. Section 4: both `#rule_tlrel` and `#rule_metadata_profile_name` say "with respect to the base IRI of E", but their mechanical rules use different base functions (`gspec:htmlBase` for links, `fn:base-uri` for the `profile` attribute), so a `base` element would affect link targets but not profile names. Choice: one base for both, including the `base` element (`Doc.heads` starts from `Doc.rootBase`). Rating: narrow (ambiguity between normative text and informative rule).
4. Section 4: "whose rel attribute has transformation as one of its space separated values". The document does not say whether `Transformation` matches. Choice: exact, case-sensitive match, as in the mechanical rule (`list:member "transformation"`). Rating: narrow (ambiguity).
5. Section 9: the entry for the property `transformationProperty` carries the markup class `-owl-FunctionalProperty`, so the namespace document's data make the property itself functional (at most one transformation property per Transformation). The prose says only that the class `TransformationProperty` is "a FunctionalProperty" and that "Each Transformation has at least one transformationProperty". Choice: the model allows one transformation property per representation of a transformation plus the "other" one, and proves functionality of each property (`tp_functional`), not of `transformationProperty`. Rating: narrow (vocabulary markup against prose).
6. Section 9: "in order to satisfy the premise of the rule in the section on and on GRDDL for HTML Profiles": garbled wording (the errata page notes duplicated words in general). Choice: read as the `#rule_profiletrans` section. Rating: narrow (editorial).
7. Test cases `loopx3` and `loopx`: the expected outputs list `rdf:resource="one.xsl"`, but the saved `loopy.xsl` emits `r:resource="one"`, which resolves to `.../td/one`. Choice: checked with `one`; `test_loopx3_file_mismatch` shows no computed graph at depths 0 to 4 contains the `one.xsl` triple. Rating: narrow (test suite).
8. Test material as served today: the `base` element of `base/xhtmlWithBaseElement` and the `glean-profile` link of `grddlProfile.html` use `https://www.w3.org/...`, while the expected output `xhtmlWithBaseElement-output` has the `http://` subject. Choice: `http://` for the base element (to match the expected output), the saved `https://` for `glean-profile` (any IRI works there). Rating: narrow (test files, served copy).
9. Test case `unknown-media-type`: the expected output is the empty graph (`empty.rdf`), but no rule makes the empty graph a GRDDL result when the only transformation's output cannot be parsed. Choice: the agent returns no result (`test_unknown_media_type`). Rating: narrow (informative test against the rules).
10. Section 3, `#rule_nstx`: "an information resource NSDOC, identified by an IRI NS". In the tests `two-transforms` and `sq2`, NS ends in `#`, which per [WEBARCH] does not identify an information resource; the namespace document is retrieved without the fragment and the triple subject is the full NS. Choice: the subject is NS as written, and dropping the fragment is part of the retrieval parameter `Web.reps`. Rating: narrow (ambiguity).
11. Section 7: "Loops in the profile/namespace structure should be detected in order to avoid infinite recursion" does not say which results a loop yields. The rules themselves have all four `loopx` outputs as results, and the test document accepts each of them. Choice: both behaviours via `Policy.loopCheck`; with the check, the agent returns the first output at every depth (`test_loopx1`); without it, depth n gives output n+1 (`test_loopx2`, `test_loopx3_loopx`). Rating: narrow (ambiguity, SHOULD).
12. Section 3, `#rule_rdfxbase`: the rule does not say with which base IRI the RDF/XML representation is parsed (the base appendix discusses transformation outputs). Choice: the document entity's base (RFC 3986 5.1.2 to 5.1.4); `xml:base` inside the document is the parser's business. Rating: narrow (ambiguity).
