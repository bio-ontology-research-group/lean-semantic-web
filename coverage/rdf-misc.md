# RDF 1.1 Datasets semantics, RDF/JSON, LDP Paging: Lean translation coverage

## Documents

All three are W3C Working Group Notes (not Recommendations); each was translated from the saved copy of its latest published version.

- RDF 1.1: On Semantics of RDF Datasets, W3C Working Group Note 25 February 2014, http://www.w3.org/TR/2014/NOTE-rdf11-datasets-20140225/ (latest: https://www.w3.org/TR/rdf11-datasets/; editor Antoine Zimmermann). Saved: `$DATA/semweb-audit-scratch/full/rdf-misc/src/rdf11-datasets.html` (text copy `rdf11-datasets.txt`). The note links an errata page for RDF 1.1 in general; no erratum concerns this note.
- RDF 1.1 JSON Alternate Serialization (RDF/JSON), W3C Working Group Note 7 November 2013, http://www.w3.org/TR/2013/NOTE-rdf-json-20131107/ (latest: https://www.w3.org/TR/rdf-json/; editors Davis, Steiner, Le Hors). Saved: `.../src/rdf-json.html` (text `rdf-json.txt`). No errata page.
- Linked Data Platform Paging 1.0, W3C Working Group Note 30 June 2015, http://www.w3.org/TR/2015/NOTE-ldp-paging-20150630/ (latest: https://www.w3.org/TR/ldp-paging/). Saved: `.../src/ldp-paging.html` (text `ldp-paging.txt`). No errata page.
- Lean files (namespace `LeanSemanticWeb.Specs.RdfMisc`, sub-namespaces `.RdfJson` and `.Paging`): `LeanSemanticWeb/Specs/RdfMisc.lean` (umbrella) and `LeanSemanticWeb/Specs/RdfMisc/{Core, Semantics, DatasetModels, DatasetExamples, RdfJson, RdfJsonExamples, Paging, PagingExamples}.lean`. No other `LeanSemanticWeb` module is imported; RDF terms, graphs and interpretations are defined locally (small, self-contained; nothing copied from other modules). There is no earlier fragment module or audit report for any of the three notes, so every observation below is new.

## Summary

- Inventory: 163 rows: 116 full, 11 simplified, 17 parameter, 0 omitted, 19 informative (datasets note: 48 full, 4 simplified, 8 parameter, 10 informative; RDF/JSON: 27 full, 2 simplified, 4 parameter, 2 informative; LDP Paging: 41 full, 5 simplified, 5 parameter, 7 informative). One row per definition, clause, algorithm step or group of examples.
- Lean: 3,470 lines in 9 files; 161 theorems (no `example` declarations), of which about 43 are pure `decide` / `decide +kernel` checks of the documents' examples and the rest are proofs. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`; the 32 main theorems checked with `#print axioms` depend at most on `propext`, `Classical.choice`, `Quot.sound`.
- Main results. Datasets: every candidate semantics of Section 3 (3.1, 3.2 both versions, 3.3 and its variant, 3.4 and its three variants, 3.5 with its three relations, 3.6) is a satisfaction relation over its own dataset-interpretations, the Section 3 commonality (same behaviour as graph entailment on datasets without named graphs) is proved for each (for 3.3 under a stated extensibility condition), the "merge" equivalence of 3.2.1 is proved, and Examples 1-24 get the verdict the note states (with counter-models for the non-entailments). RDF/JSON: `parse_serialize` proves that for every RDF graph RDF/JSON can write, the Section 4 serializer produces a document that passes every Section 3 constraint and parses back to the same set of triples; Examples 1-13 parse to the N-Triples the note gives. LDP Paging: all MUST/SHOULD clauses with formal content are decidable checks on an exchange; a reference server and client are proved to satisfy completeness (6.2.7), page size (6.2.20) and order across pages (6.2.9), and 5.1.6, and are checked on the customer-relations example end to end.
- The three most important limits, in plain words: (1) the datasets note's semantics are all parametrised by an abstract entailment regime; the RDFS examples (8, 13, 15-17, 22-24) are checked against a small fragment of RDFS with `xsd:integer` and `xsd:string`, not against full RDFS, and the general "SPARQL-ASK-compatible" claims of 3.8 are checked only on Examples 22-24. (2) JSON is a datatype, not text: JSON text syntax, IRI syntax (a parameter) and Turtle are not parsed, and the RDF/JSON parser follows choices made where the note is silent (value required, no extra keys, lang plus datatype). (3) LDP Paging is checked on a record model of HTTP; the reference server recognises only `max-triple-count`, its link clauses (6.2.8, 6.2.12-6.2.16) are verified by computation on the examples rather than proved for every configuration, and `ORDER BY`, byte sizes and the LDP base protocol are parameters or not modelled.

## Coverage table

### RDF 1.1: On Semantics of RDF Datasets

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Dataset = default graph + named graphs (IRI or blank node, graph) | `Dataset`, `NamedGraph`, `Dataset.WF`, `isGraphName` | full | WF adds unique names (RDF 1.1 Concepts). |
| 1 | List of possible denotations of graph names | - | informative | Informal list; the formalised ones are 3.3-3.5. |
| 1 | List of possible meanings of named-graph triples | - | informative | Informal list; formalised in 3.1-3.7. |
| 2.1 | A set of graphs read as union or merge | `Dataset.union`, `mergeGraphs` | full | |
| 2.2 | Carroll et al.: graph IRI denotes the pair | `pairSem` | full | Same as 3.3. |
| 2.3 | ASK without variables = entailment by default graph | `askAnswer` | simplified | Taken as the definition of the ASK answer; SPARQL evaluation not modelled. |
| 3 | RDF terms, graphs, `[I+A]`, truth of graphs (from RDF Semantics) | `Term`, `Triple`, `Graph`, `Interp`, `den`, `tripleTrue`, `graphTrueA`, `graphTrue` | full | Local copy of RDF 1.1 simple interpretations; IL partial. |
| 3 | Unspecified entailment regime E; E-interpretation, E-entailment, -equivalence, -consistency | `Regime`, `Regime.Entails/Equiv/Consistent`, `simpleRegime` | parameter | A regime is a predicate on interpretations. |
| 3 | dataset-interpretation, -entailment, -equivalence, -consistency | `DSem`, `DSem.Entails/Equiv/Consistent/Inconsistent` | full | |
| 3 | Commonality 1: same as graph entailment on datasets without named graphs | `DSem.AgreesOnPlain`; `noMeaning_agrees`, `merge_agrees`, `union_agrees`, `pair_agrees`, `ctx_agrees`, `deref_agrees`, `quad_agrees` | full | 3.3 needs `Quotable E` (Observation 5). |
| 3 | Commonality 2: defined in terms of RDF Semantics | `Regime` | parameter | Black box, as the note says. |
| 3 | Prefix table (rdf, rdfs, xsd, ex) | `ex`, `rdfType`, `rdfsSubClassOf`, `rdfsRange`, `xsd*` | full | |
| 3.1 | Informal: truth = truth of default graph | `noMeaningSem` | full | |
| 3.1 | "datasets that have equivalent default graphs are dataset-equivalent" | `noMeaning_equiv_of_dg` | full | |
| 3.1 | "arbitrary modifications of the named graphs ... logically equivalent" | `noMeaning_ng_irrelevant` | full | |
| 3.1.1 | Formalization | `noMeaningSem` | full | |
| 3.1.2 | Examples 1-5 (1 ⊭ 2, 1 ⊨ 3, 4 ⊨ 5) | `ex1_not_ex2`, `ex1_ex3`, `ex4_ex5` | full | 1 ⊭ 2 for simple entailment (counter-model). |
| 3.1.3 | Properties (prose) | - | informative | Commentary on the semantics of 3.1 (convenience, disadvantage); no requirement. |
| 3.2 | Informal: all triples true together | `mergeSem`, `unionSem` | full | |
| 3.2.1 | Formalization, first version | `mergeSem` | full | I(ng) read as I(graph of ng) (Observation 4). |
| 3.2.1 | "equivalent to ... H is the merge" | `graphs_true_iff_merge`, `mergeSem_iff`, `mergeGraphs` | full | Proved as an iff. |
| 3.2.2 | Formalization, second version (union) | `unionSem` | full | |
| 3.2.2 | Alternative presentation with A from blank(D) | `unionAltSat`, `union_alt`, `Dataset.blanks` | full | A total; only blank(D) matters. |
| 3.2 | union implies merge (sharing blank nodes is stronger) | `union_implies_merge` | full | |
| 3.2.3 | Examples 6-7 (entailment) | `ex6_ex7_union`, `ex6_ex7_merge` | full | Every regime. |
| 3.2.3 | Example 8 (RDFS-dataset-inconsistent) | `ex8_merge_inconsistent`, `ex8_union_inconsistent` | simplified | The entailment regime E is the explicit argument `Regime` of every semantics (RDFS entailment of RDF 1.1 Semantics is delegated); the verdict is checked for the instance `rdfsIntRegime`, an RDFS fragment. Status simplified: the verdict is checked only for an RDFS fragment, not for full RDFS entailment. |
| 3.2.4 | Properties, OWLIM, crawlers | - | informative | Prose; the contradiction point is Example 8. |
| 3.3 | Intuition (quoting) | - | informative | Prose. |
| 3.3.1 | `[I+A]` mapping | `den`, `Interp.Assign` | full | |
| 3.3.1 | Pair as an element of IR | `PairInterp.quote`, `quote_inj`, `quote_set`, `quote_ir`, `quote_not_lv` | simplified | Encoding of "I(n) = (n,g)" (Observation 3). |
| 3.3.1 | Bullet 1: I(n,g) iff I(n) = (n,g) (IRI name) | `PairInterp.ngTrue`, `pairSem_ng_iri` | full | |
| 3.3.1 | Bullet 2: I(D) true iff ∃A ... [I+A](n) = (n,g) | `pairSem` | full | |
| 3.3.2 | Example 9 ⊨ 10 | `ex9_ex10` | full | Every regime. |
| 3.3.2 | Example 9 ⊭ 11, 9 ⊭ 12 | `ex9_not_ex11`, `ex9_not_ex12`, `ex9Model` | full | Simple entailment; counter-model. |
| 3.3.2 | Example 13 RDFS-dataset-inconsistent | `ex13_inconsistent` | simplified | As Example 8: regime is the argument; verdict checked for `rdfsIntRegime`. Status simplified: the verdict is checked only for an RDFS fragment, not for full RDFS entailment. |
| 3.3.2 | Example 14 (metadata) | `ex14` | full | Data only; the note states no verdict. |
| 3.3.3 | "can only entail itself or ... structurally equivalent if the graph name is a blank node" | `pair_blank_name_vacuous`, `empty_entails_blank_pair` | full | Formal definition contradicts the claim (Observation 1). |
| 3.3.3 | Denotation of graph names "strictly fixed" | `pair_iri_fixed` | full | |
| 3.3.3 | Variant: graph name denotes the RDF graph | `GraphInterp`, `graphNameSem` | full | |
| 3.3.3 | Variant: names of the same graph interchangeable | `graphName_interchangeable` | full | |
| 3.4 | Intuition (contexts) | - | informative | Prose. |
| 3.4.1 | "[I+A](n) is an RDF graph" | `CtxInterp.graphOf` | simplified | Which resources are graphs is extra structure (Observation 6). |
| 3.4.1 | Bullet 1: [I+A](ng) true if [I+A](n) is a graph E-entailing G | `CtxInterp.ngTrue` | full | |
| 3.4.1 | Bullets 2-3: I(D) | `ctxSem` | full | "if" read as "iff" ("false otherwise"). |
| 3.4.2 | Example 15 ⊨ 16 | `ex15_ex16`, `rdfsInt_sc'` | simplified | As Example 8. Status simplified: the verdict is checked only for an RDFS fragment, not for full RDFS entailment. |
| 3.4.2 | Example 15 ⊭ 17 | `ex15_not_ex17`, `g15b_not_google` | simplified | As Example 8; counter-model for the fragment. Status simplified: the verdict is checked only for an RDFS fragment, not for full RDFS entailment. |
| 3.4.2 | Example 18 consistent | `ex18_consistent` | full | Simple entailment. |
| 3.4.3 | Truth preserved under equivalent replacement | `ctx_replace_equiv` | full | |
| 3.4.3 | Inferences can be added | `ctx_add_inferences` | full | Under `p.2 ⊨ p.2 ++ inf p` (needed with blank nodes). |
| 3.4.3 | Sindice | - | informative | Prose. |
| 3.4.4 | Variant 1: default graph universal | `ctxUniversalSem` | full | |
| 3.4.4 | Variant 2: name denotes a resource associated with a graph | `CtxAssocInterp`, `ctxAssocSem` | full | Formally the same shape as 3.4.1. |
| 3.4.4 | Variant 3: one E-interpretation per named graph | `CtxMultiInterp`, `ctxMultiSem`, `ctxMulti_consistent` | full | |
| 3.5.1 | Dereferencing function d | `dOf` | parameter | `d : String → Graph`; blank names give the empty graph. |
| 3.5.1 | Relations equals / subgraph of / entailed by | `DerefRel`, `relHolds`, `relHoldsRev` | full | Literal and reversed reading (Observation 2). |
| 3.5.1 | I(D) | `derefSem` | full | |
| 3.5.2 | Offline, "equals": only empty named graphs true | `offline_equals` | full | |
| 3.5.2 | Offline, "subgraph of" / "entailed by" claims | `offline_subgraph_literal`, `offline_entailedBy_literal`, `offline_subgraph_rev`, `offline_entailedBy_rev` | full | True only under the reversed reading. |
| 3.5.2 | "equals: named graph do not provide extra entailments" | `deref_no_extra` | full | Proved for every relation. |
| 3.5.3 | Different entailments depending on the state of the Web | `web_dependence` | full | Simple entailment. |
| 3.6.1 | Quad-interpretation (IR,IP,IEXT,IS,IL,LV) | `QuadInterp`, `toInterp`, `Interp.toQuad` | full | |
| 3.6 | Quads from named graphs; truth of quads | `Quad`, `Dataset.quads`, `quadTrue`, `quadSem` | full | Simple version only. |
| 3.6.1 | Extension to arbitrary regimes; does Example 19 RDFS-entail 20? | `ex19_not_ex20_simple` | informative | A question the note leaves open, no requirement; only the simple verdict (no) is proved, `ex19_not_ex20_simple`. |
| 3.6.2 | Temporal / fuzzy / annotated RDF | - | informative | References to other proposals; no requirement. |
| 3.7 | Quoted graphs via a literal | `quotedGraph`, `ex21`, `ex21_quotes` | parameter | The datatype IRI and the parser of the quoting syntax (Turtle in Example 21, delegated) are the arguments `dt` and `parse` of `quotedGraph`. |
| 3.8 | ASK answer; dataset of an ASK query | `AskQuery`, `askAnswer`, `AskQuery.toDataset` | simplified | As 2.3. |
| 3.8 | SPARQL-ASK-compatible | `SparqlAskCompatible` | full | |
| 3.8 | Examples 22-24 | `ask23`, `ask24`, `ctx_ex22_q23`, `ctx_ex22_not_q24` | full | `rdfsIntRegime`. |
| 3.8 | Pair semantics not compatible | `pair_ex22_not_q23`, `pair_not_ask_compatible` | full | For 3.3 with `rdfsIntRegime`. |
| 4 | Declaring the semantics (voiD, service description, Example 25) | - | informative | No formal content; the note says nothing was retained. |

### RDF 1.1 JSON Alternate Serialization (RDF/JSON)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction | - | informative | No formal content. |
| 2 | Conformance, RFC 2119 | - | informative | No formal content. |
| (refs) | JSON values (RFC 4627) | `JVal`, `JVal.beq`, `parseText`, `serializeText`, `parseText_serializeText` | parameter | JSON values are the datatype the translation works on; the JSON text grammar of RFC 4627 is the explicit argument `jsonParse` / `jsonPrint` of `parseText` / `serializeText`. |
| (refs) | RDF abstract syntax (RDF 1.1 Concepts) | `JTerm`, `JTriple`, `JGraph`, `WFGraph`, `validSubj`, `validObj` | full | Literals carry a datatype; language-tagged ones `rdf:langString`. |
| (refs) | IRI syntax | `IriCheck` | parameter | Assumed: no IRI starts with `_:`. |
| 3 | Root object is a single JSON object | `wfDoc` | full | Section 3 is marked non-normative (Observation 13). |
| 3 | Each unique subject is a key of the root | `wfDoc`, `subjKeyOk`, `wfDoc_serialize` | full | |
| 3 | No root key more than once | `keysNodup`, `dup_root_rejected` | full | |
| 3 | Subject object: keys are predicate URIs | `validSubjectObj` | full | IRI check is the parameter. |
| 3 | No predicate key more than once | `validSubjectObj`, `dup_pred_rejected` | full | |
| 3 | Predicate value is an array of JSON objects | `validSubjectObj` | full | Empty arrays allowed (not forbidden). |
| 3 | `{ "S" : { "P" : [ O ] } }` | `convert`, `convSubj`, `convPred`, `convValue` | full | |
| 3 | `type`: one of uri, literal, bnode (required) | `validValueObj`, `missing_type_rejected` | full | |
| 3 | `value`: URI, lexical form or blank node label | `validValueObj`, `termOf` | simplified | Read as required (Observation 17); bnode value `_:label` (Observation 18). |
| 3 | `lang` optional, must not be empty | `langOk`, `empty_lang_rejected` | full | |
| 3 | `datatype` optional | `datatypeOk` | full | With `lang`, only `rdf:langString` (Observation 16). |
| 3 | Blank node subjects follow Turtle nodeID | `nodeIDOk`, `IriCheck.nodeID`, `isBNLabel`, `pnCharsBase`, `pnCharsU`, `pnChars`, `bad_label_rejected` | parameter | The Turtle `nodeID` production is the explicit field `IriCheck.nodeID`; the default is Turtle 1.1 BLANK_NODE_LABEL (Observation 15). |
| 3 | `lang`/`datatype` should only be used with literal | `valueShould`, `wfShould`, `lang_on_uri_should` | full | SHOULD-level check. |
| 3 | Keywords case-sensitive and lowercase | `valueKeys`, `validValueObj`, `uppercase_rejected` | full | No other keys allowed (Observation 17). |
| 3-4 | Parser (JSON value to graph) | `parse`, `keyToSubj`, `termOf`, `parse_isSome` | full | Total; `none` exactly on non-documents. The note has no parsing algorithm. |
| 4 | Step 1: start the root object | `serialize` | full | |
| 4 | Step 2: group triples by subject | `subjects`, `dedup`, `mem_dedup`, `nodup_dedup` | full | |
| 4 | Step 3.1: subject object | `serialize` | full | |
| 4 | Step 3.2: group by predicate | `predsOf` | full | |
| 4 | Step 3.3.1-3.3.2: value array, select triples | `objsOf` | full | |
| 4 | Step 3.3.3.1-2: value object, uri case | `valueKvs`, `valueObj` | full | |
| 4 | Literal case: type literal, value lexical form | `valueKvs` | full | |
| 4 | Literal with language: `lang` | `valueKvs` | full | |
| 4 | Typed literal: `datatype` | `valueKvs` | simplified | Omitted for `xsd:string` and `rdf:langString` (Observation 16). |
| 4 | Blank node object: type bnode, value `_:` + label | `valueKvs` | full | |
| 4 | Push value object; add predicate key | `serialize` | full | |
| 4 | Root key: URI, or `_:` + label | `subjKey`, `subjKey_inj`, `keyToSubj_subjKey` | full | |
| 4 | Serializer output conforms; round trip | `wfDoc_serialize`, `convert_serialize_mem`, `parse_serialize` | full | |
| 5 | Examples 1-13 | `ex1_parse` ... `ex11_parse`, `ex13`, `ex7_text_unbalanced`, `ex7Nested_rejected`, `ser_nt2`, `ser_nt8`, `roundtrips` | full | Example 7 corrected (Observation 14). |
| A | Media type, extension, encoding | `mediaType`, `fileExtension`, `defaultEncoding` | parameter | Constants; encoding is outside the model. |

### Linked Data Platform Paging 1.0

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction | - | informative | Non-normative. |
| 2.1 | Terms re-used from LDP | - | informative | Non-normative; LDP itself is not modelled. |
| 2.2 | Paged resource | `PagedResource` | full | One instant; changes are lists of snapshots. |
| 2.2 | Page sequence P1..Pn; combining pages | `PagedResource.pages`, `PagedResource.combined` | full | |
| 2.2 | In-sequence page resource | `PagedResource.inSeq` | full | |
| 2.2 | First page link | `isFirstLink` | full | |
| 2.2 | Next page link (context Pi, target Pi+1) | `isNextLink`, `nextIn` | full | |
| 2.2 | Last page link | `isLastLink` | full | |
| 2.2 | Previous page link | `isPrevLink` | full | |
| 2.2 | Paging link | `isPagingLink` | full | |
| 2.2 | Forward / backward traversal | `forwardTraversal`, `backwardTraversal`, `ex_traversals` | full | Fuel bounds the steps. |
| 2.3 | Namespace `http://www.w3.org/ns/ldp#` | `ldp` | full | |
| 3 | Conforming client / server | clause checks; `crServer_conforms` | simplified | No single conformance predicate; clauses are checked one by one. |
| (HTTP) | Requests, responses, Link headers, Prefer | `Request`, `Response`, `Link`, `Prefer` | parameter | Record model of HTTP; the protocol itself is not modelled. |
| 4 | Examples 1-11 | `pref500_hint`, `ex4_ex6_ex8_conform`, `ex6_ex8_merge_eq_ex2`, `ex6_etag_mismatch`, `ex9_ex10_ex11` | full | Observations 20, 24. |
| 5.1.1 | Clients advertise paging on retrievals | `c511`, `client_requests_advertise` | full | |
| 5.1.2 | Clients capable of forward or backward traversal | `traverse`, `clientGet` | simplified | Reference client does forward traversal. |
| 5.1.3 | Must not assume paging links unchanged | `traverse` | simplified | Reference client re-reads links from each response; no general statement. |
| 5.1.4 | Must not assume links always accessible | `traverse` | simplified | Reference client stops with `failed` on non-success. |
| 5.1.5 | Should not treat changed sequence as the resource | `ClientResult.treatedAsResource`, `canonicalEtags` | full | |
| 5.1.6 | 303 target not a replacement for the resource | `clientGet`, `clientGet_303_not_full` | full | |
| 5.2 | Hint parameters max-triple-count / max-member-count / max-kbyte-count | `hintNames`, `Prefer.hint`, `parseDec`, `unquote` | full | Quoted string or token. |
| 5.2 | Presence of a parameter, not the preference alone, signals paging | `Prefer.signalsPaging`, `bare_prefer_no_paging` | full | |
| 5.2.1 | Clients should handle server-initiated paging | `clientGet` | full | 200 with `ldp:Page` type link starts a traversal. |
| 6.1 | Paging considerations | - | informative | Non-normative; its guarantee is 6.2.7. |
| 6.2.1 | SHOULD allow retrieving large LDP-RSs in pages | `serve` | simplified | No formal content beyond the reference server. |
| 6.2.2 | MAY page any resource | `PagedResource` (generic item type) | informative | A permission (MAY); no constraint. |
| 6.2.3 | MAY vary paging over time | - | informative | A permission (MAY); no constraint. |
| 6.2.4 | SHOULD respect hints | `c624`, `c6220`, `ex6_respects_hints` | full | Every hint LDP Paging defines (`hintNames`) is honoured, page size measured by the delegated `measure`. |
| 6.2.5 | MAY ignore zero hints | `c6220`, `pageSize` | full | |
| 6.2.6 | SHOULD NOT initiate paging unless the client signals; 303 to first page | `c626should`, `crServer_no_hint` | full | |
| 6.2.7 | All state present throughout the traversal is on some page | `c627`, `c627b`, `c627b_iff`, `serve_c627_static`, `serve_combined` | full | Server proved for an unchanged state only. |
| 6.2.8 | MUST canonical link with etag on successful responses | `hasCanonical`, `c628` | full | Observation 20. |
| 6.2.8 | SHOULD the same on 4xx | `c628should` | full | |
| 6.2.9 | MAY add/remove pages; MUST keep communicated order | `orderedAcross`, `c629`, `chunks_ordered` | full | |
| 6.2.9 | SHOULD add pages only at the end of an unordered sequence | `c629should` | full | |
| 6.2.10 / 6.2.11 / 6.2.14 | MAY first / last / previous page links | `optionalLinksCorrect` | full | Permission; links provided must be correct. |
| 6.2.12 | MUST next page link on non-final pages | `c6212` | full | |
| 6.2.13 | MUST NOT next page link on the final page | `c6213` | full | Any `rel="next"` (Observation 25). |
| 6.2.15 | MUST NOT previous page link on the first page | `c6215` | full | |
| 6.2.16 | MUST `ldp:Page` type link on pages | `c6216` | full | |
| 6.2.17 | SHOULD 410 Gone for abandoned sequences | `c6217should` | full | |
| 6.2.18 | SHOULD support max-triple-count | `pageSize`, `serve_page_size` | full | |
| 6.2.19 | SHOULD support max-kbyte-count | `c6220`, `hintLimit` | parameter | Byte size is a measure parameter; reference server does not recognise it. |
| 6.2.20 | MUST honour all recognised hints | `c6220`, `serve_page_size` | full | Observation 26. |
| 7.1.1 | Membership and containment triple of a member on the same page | `c711`, `ex14_15_c711` | full | Triples given as functions of the member. |
| 7.1.2 | SHOULD support max-member-count | `c6220` | parameter | Member count is a measure parameter; not recognised by the reference server. |
| 7.2 | Ordering of members across pages (non-normative), Examples 12-15 | `ex14_criteria`, `ex13_not_page`, `ex14_15_ascending`, `ex14_text_descending_fails`, `ex15_prev_link_wrong` | full | Observations 21, 22. |
| 7.3.1 | MAY communicate order; MUST be consistent across pages | `c731` | full | |
| 7.3.2 | MUST pageSequence link; target holds `ldp:pageSortCriteria` triple | `pageSequenceLinks`, `c732`, `readCriteria` | full | |
| 7.3.3 | Criteria form an rdf:List, priority order | `readList`, `readCriteria`, `sortLe` | full | |
| 7.3.3 | Order as SPARQL ORDER BY | `sortLe` (argument `cmp`) | parameter | ORDER BY comparison is a parameter. |
| 7.3.4 | MUST pageSortPredicate per criterion | `readCriterion`, `Criterion.predicate` | full | |
| 7.3.5 | MUST pageSortOrder per criterion; Ascending / Descending | `readCriterion`, `isAscending` | full | Other values read as descending in `sortLe` (no meaning assigned). |
| 7.3.6 | MAY collation; MUST omit when not applicable; codepoint default | `c736`, `Criterion.collation`, `sortLe` | parameter | Whether a collation applies is decided by SPARQL ORDER BY ([sparql11-query]) and is the explicit argument `usesCollation`; the codepoint default is `sortLe` with `none`. |
| 8 | Security considerations | - | informative | Non-normative. |
| A | Stateless paging; Examples 16-17 | `ex16`, `ex17`, `ex16_ex17` | full | Observation 23. |
| C | Change history | - | informative | Non-normative. |

## Validation

- Datasets note: every example with a stated verdict is checked. Examples 1-5 (3.1: `ex1_not_ex2`, `ex1_ex3`, `ex4_ex5`); 6-8 (3.2: `ex6_ex7_union`, `ex6_ex7_merge`, `ex8_merge_inconsistent`, `ex8_union_inconsistent`); 9-13 (3.3: `ex9_ex10`, `ex9_not_ex11`, `ex9_not_ex12`, `ex13_inconsistent`); 15-18 (3.4: `ex15_ex16`, `ex15_not_ex17`, `ex18_consistent`); 19-20 (3.6, simple only: `ex19_not_ex20_simple`); 21 (`ex21_quotes`); 22-24 (3.8: `ask23`, `ask24`, `ctx_ex22_q23`, `ctx_ex22_not_q24`, `pair_ex22_not_q23`, `pair_not_ask_compatible`). Non-entailments use explicit counter-models (`factI`, `pairModel`, `ctxModel`, `quadFacts`, `allTrueI`); `factI_rdfsInt` proves those models satisfy the RDFS fragment. Positive verdicts that need no vocabulary are proved for every regime.
- Datasets note, stated properties: `noMeaning_equiv_of_dg`, `noMeaning_ng_irrelevant`, `graphs_true_iff_merge` / `mergeSem_iff`, `union_alt`, `pair_iri_fixed`, `graphName_interchangeable`, `ctx_replace_equiv`, `ctx_add_inferences`, the offline claims of 3.5.2, `deref_no_extra`, `web_dependence`, and the Section 3 commonality for every semantics.
- RDF/JSON: Examples 1, 3, 5, 7 (corrected), 9, 11 parse to exactly the N-Triples of Examples 2, 4, 6, 8, 10, 12 (`ex*_parse`); Example 13 both ways; the serializer on Examples 2 and 8 gives the JSON of Examples 1 and 7 up to member order (`ser_nt2`, `ser_nt8`); round trips on all example graphs (`roundtrips`); seven malformed documents are rejected. General: `wfDoc_serialize`, `parse_serialize`.
- LDP Paging: Examples 3-8 checked against 6.2.6, 6.2.8, 6.2.12, 6.2.13, 6.2.15, 6.2.16, 6.2.20 (`ex4_ex6_ex8_conform`); the two pages merge to Example 2 (`ex6_ex8_merge_eq_ex2`); Examples 9-11 links (`ex9_ex10_ex11`); Examples 13-15 (criteria resource, pageSequence consistency, 7.1.1, ascending order); Examples 16-17. The reference server reproduces the example pages exactly (`crServer_pages`), passes every checked clause on all three URIs (`crServer_conforms`), and the reference client recovers the whole state with one canonical ETag (`client_end_to_end`). General: `chunks_flatten`, `chunks_size`, `chunks_ordered`, `serve_page_size`, `serve_combined`, `serve_c627_static`, `c627b_iff`, `clientGet_303_not_full`.
- No official test suite exists for the datasets note or RDF/JSON. The LDP Paging test suite is an editor's draft (cited in D.2) and was not fetched.

## Stated claims not proved

- Datasets 3.6.2: "With this semantics, all inferences that are valid with normal RDF triples are preserved" (not proved; only the plain-dataset agreement `quad_agrees`).
- Datasets 3.8: "a semantics where each named graph defines its own context is “SPARQL-ASK-compatible”" — checked on Examples 22-24 only, not proved in general (the general statement needs constructions of interpretations that separate graph names).
- Datasets Section 3 commonality for 3.3 is proved only under `Quotable E` (every E-interpretation can be enlarged to hold the pairs); for an arbitrary abstract regime it can fail (Observation 5).
- Datasets 3.4.3 "it is semantically valid to store both the original and any entailed datasets" (prose; covered only by `ctx_add_inferences`).
- LDP Paging 6.2.7 for a resource that changes during the traversal: the clause is a predicate (`c627`), but the reference server is proved complete only for an unchanged state.
- LDP Paging: the reference server's link clauses (6.2.8, 6.2.12, 6.2.13, 6.2.15, 6.2.16) and 6.2.6 are verified by computation on the customer-relations configuration, not proved for every configuration.

## Observations

1. 3.3.3, "In this case, a named graph pair can only entail itself or a graph that is structurally equivalent if the graph name is a blank node." Under the formalization of 3.3.1 a blank node may be mapped to any pair, so a pair `(_:b, g)` is entailed by every dataset, even the empty one, whatever `g` is (`pair_blank_name_vacuous`, `empty_entails_blank_pair`); Example 10 holds for this reason, not by structural equivalence. Choice: formalised as written. Possible defect in normative text (the note's own formal definition contradicts its stated property; the note as a whole is informative).
2. 3.5.1, "I(ng) is true if d(n) equals (respectively, is a subgraph of, is entailed by) G", against 3.5.2, "if the relation is “equals” or “subgraph of”, only empty named graphs can be true; if the relation is “entails by”, then only named graphs containing axiomatic triples are true". With d(n) empty, "d(n) is a subgraph of G" and "d(n) is entailed by G" hold for every G, so offline every named graph is true; the 3.5.2 claims hold only with the relations reversed (G a subgraph of d(n), G entailed by d(n)). Choice: both readings (`relHolds`, `relHoldsRev`, flag `rev`); `offline_subgraph_literal`, `offline_entailedBy_literal` vs `offline_subgraph_rev`, `offline_entailedBy_rev`. Possible defect in normative text (internal contradiction of the note).
3. 3.3.1, "I(n,g) is true if and only if I(n) = (n,g)". The pair must be a member of the universe IR, which RDF interpretations do not provide. Choice: an injective (up to set equality of graphs) map `quote` into IR whose values are not literal values; without the last condition Example 13 would not be inconsistent. Narrow (ambiguity).
4. 3.2.1, "I(D) is true if and only if I(G) is true and for all ng in NG, I(ng) is true". I(ng) for a pair is not defined in this semantics. Choice: truth of the graph of the pair. Narrow (ambiguity).
5. Section 3, "they behave identically on datasets that do not contain named graphs". For 3.3 this needs every E-interpretation to extend to one holding all pairs; for an abstract regime whose models cannot be enlarged it fails. Choice: proved under `Quotable E`. Narrow (ambiguity).
6. 3.4.1, "[I+A](ng) is true if [I+A](n) is an RDF graph and E-entails G". Which resources are RDF graphs is not part of an E-interpretation; "if" is read as "iff" given "I(D) is false otherwise". Choice: `graphOf` as extra structure of a dataset-interpretation. Narrow (ambiguity).
7. 3.5.1, "Let d be the function that maps an IRI to an RDF graph". Graph names may be blank nodes. Choice: d(blank node) is the empty graph. Narrow (ambiguity).
8. 3.4.4, "for a named graph (n,G), I(n) E-entails the default graph". I(n) is a resource; it is read as the graph it denotes. Choice: via `graphOf`. Narrow (ambiguity).
9. 3.6.1, "(IR,IP,IEXT,IS,IL,LV) where IR, IP, IS, IL and LV are defined as in RDF". RDF 1.1 Semantics has no LV. Choice: `LV` kept as a predicate. Narrow (ambiguity).
10. 3.7, Example 21 uses `rdfex:Property`; `rdfex:` is not in the prefix table and is not declared. Choice: read as `rdf:Property`. Narrow (example).
11. 3.2.3, Example 8 relies on `"twenty"` (an `xsd:string` literal) not being an integer; the text names only `xsd:integer` as recognised. Choice: the regime fragment recognises `xsd:string` too (RDF 1.1 interpretations always do). None.
12. 3.6.1, "does the following quad set ... RDFS-dataset-entail" Example 20: the note asks, does not answer. Choice: only the simple quad semantics is formalised (no entailment). None.
13. RDF/JSON Section 3, "This section is non-normative." Section 3 is the only place that states the document structure (root object, unique keys, value-object keys, `lang` non-empty), and no section defines parsing. Choice: Section 3 translated as the conformance check. Narrow (ambiguity).
14. RDF/JSON Example 7 has five `{` and four `}` (`ex7_text_unbalanced`): the `"_:anna"` member is written inside the subject object of `about`. Read literally it is rejected (`ex7Nested_rejected`); the intended two-subject document parses to Example 8. Narrow (example).
15. RDF/JSON Section 3, "a string conforming to the nodeID production in Turtle". RDF 1.1 Turtle has no `nodeID` production (it has BLANK_NODE_LABEL), and the references list has no Turtle entry. Choice: Turtle 1.1 BLANK_NODE_LABEL. Narrow (ambiguity).
16. RDF/JSON Section 4, "If the object of the triple is an RDF Typed Literal with datatype URI D, add a key called "datatype"". In RDF 1.1 every literal has a datatype, but the examples omit it for simple literals; nothing says what a reader does with `lang` and `datatype` together. Choice: `datatype` written except for `xsd:string` and `rdf:langString`; on reading, `lang` gives `rdf:langString` and a `datatype` beside `lang` must be `rdf:langString`. Narrow (ambiguity).
17. RDF/JSON Section 3 marks only `type` as "(required)" and does not say whether other keys may occur. Choice: `value` required, no other keys. Narrow (ambiguity).
18. RDF/JSON Section 3 says `value` is "a blank node label" for a bnode, while Section 4 writes `_:` followed by the label. Choice: Section 4 (`_:label`, as in Example 7). Narrow (ambiguity).
19. RDF/JSON Appendix A, "See RFC627, section 3" (RFC 4627); Example 5's XML literal ends `Homepage>/p>`, not well-formed XML. Choice: lexical form kept as printed. Narrow (example).
20. LDP Paging 6.2.8, "a corresponding parameter value identical to the ETag of the paged resource": Example 2 gives the paged resource's ETag as `"_87e52ce291112"`, but Examples 6 and 8 announce `etag="customer-relations-v1"` (`ex6_etag_mismatch`). Choice: the examples are checked with the paged resource's ETag taken to be `customer-relations-v1`. Narrow (example).
21. LDP Paging 7.2.1, "the values of o:marketValue of all assets on the first page are no lower than the values on subsequent pages" for an ascending criterion; that is the descending order, and the allocation of Examples 14-15 satisfies the ascending one (`ex14_15_ascending`, `ex14_text_descending_fails`). Narrow (example text).
22. LDP Paging Example 15, `Link: <http://example.org/netWorth/nw1/assetContainer/?pageSortOrder>; rel="prev"`, while the first page is `?p=1`; it is not a previous page link of the sequence (`ex15_prev_link_wrong`). Narrow (example).
23. LDP Paging Appendix A, "the second page's previous page link might be: ... rel="next"" (Example 17). Choice: kept as printed; it is not a previous page link (`ex16_ex17`). Narrow (example).
24. LDP Paging Example 4, `Location: <http://example.org/customer-relations?page1>`: angle brackets are not part of the `Location` header syntax. Choice: target URI without brackets. Narrow (example).
25. LDP Paging 6.2.12 / 6.2.13, "in responses to GET requests with ... the final in-sequence page resource as the Request-URI": not restricted to successful responses, and "next page link" is by definition a link to an existing P(i+1). Choice: the clauses apply to every response; 6.2.13 forbids any `rel="next"` link. Narrow (ambiguity).
26. LDP Paging 6.2.20, "honor all hints that it recognizes": hints come per request, while pages of a sequence are fixed. Choice: a check per response; the reference server derives the page size from the hints of the request and is checked for clients that send the same hints on every request, as in Examples 3, 5, 7. Narrow (ambiguity).
27. LDP Paging Change History, "max-kbytes-count", while 5.2 defines `max-kbyte-count`. Choice: 5.2. Narrow (example).
