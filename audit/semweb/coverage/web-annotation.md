# Web Annotation Data Model and Vocabulary: Lean translation coverage

## Documents

- Web Annotation Data Model, W3C Recommendation, https://www.w3.org/TR/annotation-model/ (fetched 11 Dec 2026).
- Web Annotation Vocabulary, W3C Recommendation, https://www.w3.org/TR/annotation-vocab/ (fetched 11 Dec 2026).
- JSON-LD context, https://www.w3.org/ns/anno.jsonld (101 terms, 13 prefixes).
- Published ontology, http://www.w3.org/ns/oa# (Turtle, 67 terms).
- Errata: the guessed errata URL returned 404; https://www.w3.org/annotation/errata/ loads but its list is filled in by JavaScript and could not be retrieved, so no errata are applied.
- Lean module: `Owl2Verify/SemWeb/Full/WebAnnotation.lean` and `Owl2Verify/SemWeb/Full/WebAnnotation/*.lean` (Base, Context, Graph, Check1-3, Ontology, Compare, Vocab, Tables, ExampleData, ExamplesCheck1-4, ExamplesShould, VocabExamples, Tests). No import of another SemWeb module.

## Summary

- Items: 119 (91 full, 15 simplified, 4 parameter, 9 omitted).
- Lean: about 3,280 lines in 18 files, 208 theorems, 44 model examples plus 3 proposed variants and 13 vocabulary examples encoded.
- Limits in plain words: (1) JSON-LD is a converter for the fragment the model uses (terms, `@id`/`@vocab` coercion, lists), not a full JSON-LD processor. (2) IRIs, media types, language tags and SVG well-formedness are parameters, with a toy stand-in. (3) Selector semantics on real representations, choosing between alternatives, and the comment texts of ontology terms are not formalised; only text position, data position, text quote and range selection on character lists are.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.2 | Examples serialized as JSON-LD with the context of Vocabulary Appendix A; media type profile `http://www.w3.org/ns/anno.jsonld` | `annoContextIri`, `ctxTerms`, `toGraph` | simplified | Only the fragment of JSON-LD the model uses is converted (term definitions, coercions, lists, compact IRIs, nesting); no JSON-LD processor. The media-type string of the protocol is not a declaration. |
| 1.2 | "When the only information ... is the IRI ... that IRI is used as the value ...; with more information, the IRI is the value of the id property of the object" | `jsonAttrs`, `relationshipValueLiteral` | full | Both forms are read by the views; Observation 3. |
| 1.3 | Normative / non-normative split; RFC 2119 keywords | `Sev`, `Issue`, `mustOf`, `shouldOf` | full | MUST and MUST NOT map to `Sev.must`; SHOULD, SHOULD NOT, RECOMMENDED, NOT RECOMMENDED to `Sev.should`; MAY is the absence of a clause. |
| 1.3.1 | Media type x selector correspondence: ✔︎ MUST implement, ✘ SHOULD ignore, ? MAY implement | `Rel`, `Obligation`, `Rel.obligation`, `conformsToTable` | full | The MUST for ✔︎ cells is checked on a set of implemented combinations; SHOULD ignore and MAY are classified, not enforced. |
| 1.4 | Terminology: IRI | `Params.isIri` | parameter | RFC 3987 grammar is a parameter; `Params.toy` is a stand-in. |
| 1.4 | Terminology: Resource, Web Resource, External Web Resource | `Role`, `rolesOf` | simplified | An External Web Resource is a body, target or source not classified as one of the other roles; "dereferencable" is not modelled. |
| 1.4 | Terminology: Property (literal values), Relationship (IRI string, object with id, array) | `propertyValueLiteral`, `relationshipValueLiteral`, `propertyPreds`, `relationshipPreds`, `extraIssues` | full | Property/Relationship kinds are `modelKeys`; Observation 3 on the literal reading. |
| 1.4 | Terminology: Class, Type, Instance | `classRole`, `rdfType` | full | |
| 2 | Principles: Annotation is a rooted directed graph; Bodies and Targets; 0 or more Bodies, 1 or more Targets | `rows` (hasBody, hasTarget) | simplified | Cardinalities checked; "rooted" is not checked (any node of a graph with an `oa:Annotation` type is a root). |
| 2 | Principles: Body/Target may be a Specific Resource (segment, style, state, role); Body may be a Choice | `Role.specific`, `Role.choice`, `childCtx` | full | |
| 2 | Principle: properties of external resources are hints, not authoritative | - | omitted | Informative, no formal content. |
| 3.1 | `@context`: 1 or more values, anno.jsonld one of them, a single value as a string | `contextIssues` | full | JSON only. |
| 3.1 | `id`: exactly 1 IRI | `rows` (Annotation, `@id`), `Params.isIri` | full | In RDF an annotation without an IRI is a blank node (0 ids). |
| 3.1 | `type`: 1 or more, Annotation one of them; class Annotation | `extraIssues` (`type:Annotation`), `cAnnotation` | full | |
| 3.1 | `body`: SHOULD 1 or more, MAY 0; `target`: MUST 1 or more | `rows` | full | |
| 3.2.1 | `id` of External Web Resources: exactly 1 | `rows` (ext, `@id`) | full | |
| 3.2.1 | `format`: SHOULD exactly 1, value SHOULD be a media type (RFC 6838) | `rows`, `litRules`, `Params.isMediaType` | parameter | Media type grammar is a parameter. |
| 3.2.1 | `language`: SHOULD exactly 1, value SHOULD be a BCP 47 code | `rows`, `litRules`, `Params.isBcp47` | parameter | BCP 47 grammar is a parameter. |
| 3.2.1 | `processingLanguage`: MAY exactly 1, SHOULD be BCP 47; default from a single `language` | `rows`, `litRules`, `effectiveProcessingLanguage` | full | Read "MAY have exactly 1" as at most 1 (Observation 5). |
| 3.2.1 | `textDirection`: MAY exactly 1; MUST be ltr, rtl or auto | `rows`, `directions`, `extraIssues` | full | |
| 3.2.1 | Instances `ltr`, `rtl`, `auto` | `directions`, `ctxTerms`, `modelDirections` | full | `auto` maps to `oa:autoDirection`, which the ontology lacks (Observation 12). |
| 3.2.1 | Note: if the external resource contradicts the annotation, the resource is authoritative | - | omitted | Operational advice. |
| 3.2.2 | `type` of Body/Target: MAY have 1 or more, SHOULD be from Dataset, Image, Video, Sound, Text but MAY come from other vocabularies | `modelClasses`, `classRole` | full | Any value is allowed, so no violation exists; `Sound` is `Audio` in the context (Observation 1). |
| 3.2.2 | Classes Dataset, Image, Video, Sound, Text | `ctxTerms`, `modelClasses` | full | Maps to `dctypes:Dataset`, `StillImage`, `MovingImage`, `Sound`, `Text`. |
| 3.2.3 | IRI with fragment component allowed for `id` | `splitFragment` | full | |
| 3.2.3 | Notes on fragment limitations | - | omitted | Informative. |
| 3.2.4 | Textual Body: `id` MAY exactly 1, `type` SHOULD be TextualBody, `value` MUST be exactly 1 | `rows`, `extraIssues` (`type:TextualBody`) | full | An untyped body with `value` is read as a Textual Body missing its class. |
| 3.2.4 | Textual Bodies are assumed to have class Text; format and language apply | `effectiveTypes`, `rows` | full | |
| 3.2.5 | `bodyValue`: MAY exactly 1; MUST NOT together with `body` | `rows`, `extraIssues` (`bodyValue-excludes-body`) | full | |
| 3.2.5 | The string Body MUST be a single `xsd:string`, no datatype in the serialization, no language | `litRules` (bodyValue), `valueTerm` | full | JSON number gives `xsd:integer`, flagged. |
| 3.2.5 | The string Body MUST be read as the `value` of a Textual Body with format `text/plain`; other properties not inferred from the annotation | `bodyValueToTextualBody`, `example6_rewrites_to_example7` | full | |
| 3.2.6 | Cardinality: `body`/`target` may be arrays of IRIs or objects; each Body relates to each Target individually | `flat`, `jsonAttrs` | full | |
| 3.2.7 | Choice: `id` MAY exactly 1; `type` exactly 1 and Choice; `items` list | `rows`, `exactTypeRoles`, `Graph.listMembers` | full | `items` is an RDF list (`@list`). |
| 3.2.7 | Choice: SHOULD select one item; default is the first | `chooseDefault`, `choose` | full | Client behaviour as a function. |
| 3.3.1 | `creator`: SHOULD exactly 1 for Annotation and Body, MAY be 0 or more | `rows` | full | |
| 3.3.1 | `created`: SHOULD exactly 1, MUST NOT more than 1, `xsd:dateTime` UTC `Z` | `rows`, `litRules`, `isUtcDateTime` | full | Cardinality applied to Annotation and Body only (Observation 26). |
| 3.3.1 | `generator`: 0 or more | `pGenerator`, `childCtx` | full | |
| 3.3.1 | `generated`: MAY exactly 1, MUST NOT more, UTC `Z` | `rows` (`dcterms:issued`) | full | |
| 3.3.1 | `modified`: MAY exactly 1 for Annotation and Body, UTC `Z` | `rows`, `litRules` | full | |
| 3.3.2 | Agent `id`: SHOULD exactly 1, MUST NOT more | `rows` | full | |
| 3.3.2 | Agent `type`: SHOULD be 1 or more of Person, Organization, Software | `agentClasses`, `extraIssues` | full | |
| 3.3.2 | `name`: SHOULD exactly 1; `nickname`: SHOULD exactly 1 | `rows` | full | For `nickname` the second SHOULD ("MAY have 0") is read as at most 1, SHOULD. |
| 3.3.2 | `email` (mailto: IRI, 1 or more), `email_sha1`, `homepage` | `ctxTerms`, `relationshipPreds` | simplified | Cardinalities are MAY; the `mailto:` scheme and the SHA-1 text are not checked; `email` is a literal under the context (Observation 2). |
| 3.3.2 | Classes Person, Organization, Software | `ctxTerms` (`foaf:Person`, `foaf:Organization`, `as:Application`) | full | |
| 3.3.3 | Audience: `id` MAY exactly 1; `type` SHOULD be 1 or more from schema.org | `rows`, `extraIssues` | full | |
| 3.3.3 | Audience properties and class names MUST be prefixed `schema:` in the JSON | `audienceIssues` | full | JSON only; the bare term `Audience` of the context is accepted (Observation 22). |
| 3.3.3 | `audience` 0 or more; no access restriction implied | `childCtx` | full | The access-restriction advice is not formal. |
| 3.3.4 | `accessibility`: 0 or more | `ctxTerms` (`schema:accessibilityFeature`) | full | No clause to check. |
| 3.3.5 | `motivation`: SHOULD exactly 1 for each Annotation | `rows` | full | |
| 3.3.5 | `purpose`: 0 or more for a TextualBody | `ctxTerms` | full | No clause to check. |
| 3.3.5 | Class Motivation and the 13 instances | `modelMotivations`, `ontoTriples` | full | Descriptions of the instances are not transcribed. |
| 3.3.6 | `rights`: 0 or more, value MUST be an IRI | `iriValuedPreds`, `extraIssues` | full | Text reads "MAY be at exactly 0 or more" (Observation 6). |
| 3.3.7 | `canonical`: MAY exactly 1; MUST NOT change or delete | `rows`, `canonicalPreserved` | full | The second is a relation between two versions. |
| 3.3.7 | `via`: 0 or more IRIs | `iriValuedPreds` | full | |
| 4 | Specific Resource: `id` MAY exactly 1, `type` SHOULD be SpecificResource, `source` MUST exactly 1 | `rows`, `extraIssues` | full | |
| 4 | Class SpecificResource | `cSpecific` | full | |
| 4 | Specific Resources and Specifiers SHOULD be embedded | - | omitted | Advice about network use. |
| 4.1 | `purpose` for External Web Resources: 0 or more Motivations | `ctxTerms` | full | |
| 4.2 | `selector`: 0 or more; multiple selectors SHOULD select the same content; consumers MUST pick one | `childCtx`, `pHasSelector` | simplified | Only the cardinality is checked; "select the same content" and "pick one" are about segments of a resource not in the model. |
| 4.2.1 | FragmentSelector: exactly 1 type; `value` exactly 1; `conformsTo` SHOULD 1, MUST NOT more | `rows`, `exactTypeRoles` | full | |
| 4.2.1 | Table of fragment specifications (9 rows) | `fragmentSpecs` | full | Descriptions are the example strings. |
| 4.2.1 | The IRI with fragment is the source, `#`, the value | `fragmentIri` | full | |
| 4.2.2 | CssSelector: exactly 1 type; `value` exactly 1 | `rows`, `exactTypeRoles` | full | |
| 4.2.3 | XPathSelector: exactly 1 type; `value` exactly 1 | `rows`, `exactTypeRoles` | full | |
| 4.2.4 | TextQuoteSelector: exactly 1 type; `exact` exactly 1; `prefix`, `suffix` SHOULD 1, MUST NOT more | `rows`, `exactTypeRoles`, `litRules` | full | |
| 4.2.4 | Selection in code points, logical order; text normalized; multiple matches all match | `textQuoteMatches`, `textQuoteSelect` | simplified | Code points are characters; grapheme clusters, bidi and HTML normalization are not modelled. |
| 4.2.5 | TextPositionSelector: exactly 1 type; `start`, `end` exactly 1, non-negative integers; same normalization | `rows`, `litRules`, `textPositionSelect` | full | |
| 4.2.6 | DataPositionSelector: exactly 1 type; `start`, `end` exactly 1 | `rows`, `dataPositionSelect` | full | Non-negativity comes from the ontology range (Observation 19). |
| 4.2.7 | SvgSelector: type; `value` MAY exactly 1 and MUST be well-formed SVG XML | `rows`, `extraIssues`, `Params.wellFormedSvg` | parameter | SVG XML well-formedness is a parameter. |
| 4.2.7 | SVG dimensions relative to the source | - | omitted | Needs the source representation. |
| 4.2.8 | RangeSelector: exactly 1 type; `startSelector`, `endSelector` exactly 1; SHOULD be of the same class | `rows`, `extraIssues`, `rangeSelect` | full | |
| 4.2.9 | `refinedBy`: 1 or more selectors; alternatives | `childCtx` | simplified | Semantics of refinement (apply to the result of the first) is not defined over an abstract source. |
| 4.3 | `state`: 0 or more; MUST pick one if different; states processed before selectors and styles | `childCtx`, `Stage`, `processingOrder` | simplified | Order stated; "pick one" is not modelled. |
| 4.3.1 | TimeState: type; `sourceDate` UTC; `sourceDateStart`/`sourceDateEnd` at most 1 and together; `sourceDate` excludes them; `cached` | `rows`, `extraIssues`, `litRules` | full | |
| 4.3.2 | HttpRequestState: type; `value` exactly 1 | `rows`, `exactTypeRoles` | full | |
| 4.3.3 | `refinedBy` for States: states or selectors | `childCtx` | full | |
| 4.4 | Style: `type` MAY, then MUST be CssStylesheet; `stylesheet` 0 or 1; `styleClass` 0 or more | `rows`, `extraIssues` | full | |
| 4.4 | Hints not requirements; unknown `styleClass` MUST be ignored | `effectiveStyleClasses` | simplified | The stylesheet's classes are an argument (no CSS parser). "MUST NOT assume processed" is not formal. |
| 4.5 | `renderedVia`: 0 or more | `pRenderedVia`, `ctxTerms` | full | |
| 4.6 | `scope`: 0 or more | `ctxTerms` | full | |
| 5.1 | Collection: `@context`, `id` exactly 1, `type` with AnnotationCollection, `label` SHOULD, `total` SHOULD exactly 1 nonnegative integer | `contextIssues`, `rows`, `litRules`, `extraIssues` | full | |
| 5.1 | `first`: exactly 1 if total > 0, embedded or IRI; `last`: SHOULD if total > 0 | `extraIssues` | full | |
| 5.1 | Traversal discovers all annotations | `traverse` | simplified | Store lookup is a parameter; fuel bounds the number of pages. |
| 5.2 | Page: `@context` (MUST unless embedded, SHOULD NOT if embedded), `id`, `type` | `contextIssues`, `embeddedPageContextIssues`, `rows` | full | |
| 5.2 | `partOf` SHOULD exactly 1; `items` MUST be an array of 1 or more Annotations; `startIndex` SHOULD exactly 1, MUST NOT more, nonnegative | `rows`, `pageItemsIssues`, `litRules` | full | |
| 5.2 | `next` MUST if not last; `prev` SHOULD if not first | `extraIssues` | full | Position is derived from `startIndex`, items count and the total; fallback in Observation 36. |
| A | Table of media types and selectors (11 rows, 7 columns) | `tableA`, `tableEntry` | full | |
| A.1 | Additional combinations (non-normative; 5 rows) | `tableA1` | full | Daggers not recorded. |
| B | Complete example (non-normative) | `ex41` | full | |
| C | Index of JSON keys (non-normative) | `modelKeys`, `context_terms_not_in_model` | full | |
| D | Sets of Bodies and Targets: Composite, List, Independents (non-normative, "Proposed Model") | `cComposite`, `cList`, `cIndependents`, `rows` | simplified | `id` and `type` clauses only; examples 42-44. |
| E, F | Acknowledgments; exit criteria (non-normative) | - | omitted | |
| 3.2.1-5.2 | The 44 numbered examples of the model | `ex1` ... `ex44`, `modelExamples`, `ex42p` ... `ex44p` | full | Each checked for MUST clauses (JSON) and agreement with the graph check; see Validation. |
| V 1.1 | Namespaces: 11 prefixes of the vocabulary (the context has 13) | `ctxPrefixes`, `expandIri` | full | |
| V 1.3 | Conformance: RFC 2119 keywords incl. REQUIRED, RECOMMENDED, OPTIONAL | `Sev`, `VEntry.required`, `profileIssues` | full | REQUIRED is read as MUST, RECOMMENDED as SHOULD. |
| V 2.1 | 21 classes of `oa:`, each with its IRI line | `vocabEntries`, `iriMismatches` | full | Two IRI lines of Section 2.2 and one of D are wrong (Observation 14). |
| V 2.1 | "Sub Class Of" lines (Choice, CssSelector, CssStyle, DataPositionSelector, FragmentSelector, HttpRequestState, Motivation, RangeSelector, SpecificResource, SvgSelector, TextPositionSelector, TextQuoteSelector, TimeState, XPathSelector) | `VEntry.subClassOf`, `vocab_not_in_ontology`, `ontology_not_in_vocab` | full | Equal to the ontology. |
| V 2.1 | "Super Class Of" lines (Selector, State, Style) | `VEntry.superClassOf`, `selector_superclass_line` | full | The Selector line omits three subclasses (Observation 15). |
| V 2.1 | "Required / Recommended / Other Predicates" of 17 classes | `VEntry.required`, `recommended`, `other`, `profileIssues` | full | Checked on graphs; unconditional `as:first`, `as:next` clash with the model (Observation 8). |
| V 2.1 | "Range Of" lines (Motivation, Selector, State, Style) | `VEntry.rangeOf`, `range_of_lines` | full | Incomplete for Selector and Direction (Observation 15). |
| V 2.1 | "Equivalent Classes: as:Note" for TextualBody | `VEntry.equivClasses`, `vocab_not_in_ontology` | full | Not in the ontology (Observation 16). |
| V 2.1 | Examples 1-17 of the classes | `VocabExamples` | simplified | 12 of 17 encoded as graphs (those printed with the class: 1, 2, 3, 5, 7, 10, 11, 15, 16 plus 19, 26, 66, 67 from later sections); the rest (4, 6, 8, 9, 12, 13, 14, 17) repeat selector shapes already encoded. |
| V 2.2 | 29 properties: IRI line, Domain, Range, Sub Property Of, Equivalent Properties | `vocabEntries`, `vocab_not_in_ontology`, `ontology_not_in_vocab`, `rangeIssues` | full | Datatype and class ranges checked on graphs; domains as entailment (`entailedTypes`). |
| V 2.3 | 13 Motivation individuals and 3 Direction individuals, 2 `Prefer...` resources | `vocabEntries`, `ontoTriples` | full | `oa:autoDirection` missing from the ontology (Observation 12). |
| V 2.3 | Examples 63-64 (HTTP `Prefer` headers) | - | omitted | HTTP syntax, protocol document. |
| V 3.1 | 11 classes of recommended ontologies: IRI, equivalences, "Range Of", Required/Recommended Predicates (as:OrderedCollection, as:OrderedCollectionPage) | `vocabEntries` | simplified | The facts the vocabulary states are transcribed; the external ontologies (ActivityStreams, DC, FOAF, schema.org) are not. |
| V 3.2 | 27 properties of recommended ontologies: IRI, Domain, Range, Equivalent Properties | `vocabEntries`, `rangeIssues` | simplified | Same limit. |
| V 4 | Extensions by CURIE keys for prefixes in the context | `keyPred` | full | |
| V 4 | Extension contexts MUST NOT redefine existing keys | `extensionContextOk` | full | |
| V 4 | Implementations MUST ignore unfamiliar properties | `droppedKeys`, `jsonAttrs` | full | |
| V 4 | Context SHOULD be made available; servers SHOULD preserve; context association; avoid arrays of arrays | - | omitted | Deployment advice; nested arrays are dropped by `jsonAttrs`. |
| V A | JSON-LD context: 13 prefixes, 100 printed terms (101 in the file) | `ctxPrefixes`, `ctxTerms`, `vocabAppendixTerms`, `appendix_a_vs_context` | full | Compared with the model's key index in `Context`. |
| V B | Frames: annotation, collection, page | `annotationFrame`, `collectionFrame`, `pageFrame` | simplified | Embed flags only (non-normative); no framing algorithm. |
| V C | Extending Motivations: new motivation MUST be an `oa:Motivation`, `skos:broader` SHOULD | `newMotivationIssues` | full | |
| V D | Proposed definitions: Composite, Independents, List | `vocabEntries` (D.1-D.3), `cComposite` ... | full | Non-normative; IRI of List is wrong in the text. |
| V E, F, G, H | Exit criteria, changes, acknowledgments, references | - | omitted | Non-normative. |
| O | Ontology: 21 classes, 2 resources (`PreferContained...`), 29 properties, 15 individuals | `ontoTriples`, `ontoLabels` | full | Comments and header (dc:title, dcterms:creator, version info) not transcribed. |
| O | Ontology against vocabulary: types, subclass, domain, range, instance-of, labels | `vocabNotInOntology`, `ontologyNotInVocab`, `labels_are_local_names`, `ontology_closed` | full | |
| O | Ontology against context: terms with no key, keys with no term | `context_iris_not_in_ontology`, `ontology_not_in_context` | full | |

## Validation

All checks are theorems proved by `decide +kernel` (kernel evaluation, no `native_decide`).

- **The 44 numbered examples of the model** (`ExampleData`: `ex1` to `ex44`, converted mechanically from the saved text; `ExamplesCheck1` to `ExamplesCheck4`, `ExamplesShould`): for each, `exN_must` states the exact MUST-level clauses the JSON check reports and `exN_agree` states that the JSON check and the check over the RDF graph made by `toGraph` report the same clauses (MUST and SHOULD). Examples 1 to 41 violate no MUST. Examples 42 to 44 (Appendix D) violate one (`ExternalWebResource @id:min`, Observation 10); `ex42p` to `ex44p` write the class as `oa:Composite` etc. and are valid. `should_counts` (in `ExamplesShould`) fixes the number of SHOULD-level clauses each example violates (0 for Example 38, 3 to 8 for the others, mostly creator, created, motivation).
- **Examples of the vocabulary** (`VocabExamples`: 13 graphs, Examples 1, 2, 3, 5, 7, 10, 11, 15, 16, 19, 26, 66, 67): `vex_model_must` (only datatype clauses are violated, Observation 17), `vex_ranges`, `vex_profile_required`, `vex11_entailed`, `vex26_entailed`.
- **Negative tests** (`Tests`, `neg_*`, `ok_*`): about 60 documents each breaking one clause (every MUST row of `rows`, every `exactTypeRoles` role, the literal rules, the conditional clauses of collections, pages and time states, the JSON-only clauses); each theorem says the clause is reported (and, where visible in RDF, also by `checkGraph`), several say the document is otherwise valid.
- **Context** (`Context`): `ctx_size`, `ctx_terms_unique`, `model_terms_missing_from_context`, `context_terms_not_in_model`, `relationships_not_coerced`, `properties_coerced`, `audio_is_sound`.
- **Ontology against vocabulary** (`Compare`): `ontology_size`, `vocab_counts`, `vocab_not_in_ontology`, `ontology_not_in_vocab`, `iri_line_mismatches`, `selector_superclass_line`, `range_of_lines`, `labels_are_local_names`, `ontology_closed`, `context_iris_not_in_ontology`, `ontology_not_in_context`, `vocab_terms_not_in_ontology`, `appendix_a_vs_context`, `no_oa_ltr`.
- **Tables and algorithms of the text** (`Tests`): `tables_shape`, `tableA_examples`, `table_obligations`, `conformance_plain_text`, `fragment_table_and_iri` (Example 20's IRI), `fragment_split` (Example 4), `text_selectors` ("efg" from the alphabet, Section 4.2.4/4.2.5), `data_and_range`, `processing_order`, `style_class_ignored`, `choice_defaults`, `canonical_rule`, `processing_language_default`, `textual_body_text_class`, `traverse_two_pages`, `extension_rule`, `frames_in_context`, `unknown_keys_dropped`, `example6_rewrites_to_example7`, `example6_graph_matches_example7` (Examples 6 and 7 are equivalent), `relationship_literal_reading`, `ex40_profile`, `ex38_profile`.
- No test suite exists for the Web Annotation documents in this repository; the W3C implementation report was not used.
- **Earlier fragment module**: none for this area (`Owl2Verify/SemWeb/*.lean` has no Web Annotation module; `audit/semweb/vocabularies.md` does not cover it), so no earlier headline finding is re-stated.

## Stated claims not proved

- Model 5.1: "By starting with the first Annotation in the first Page, and traversing the Pages to the last Annotation of the last Page, all Annotations in the Collection will have been discovered." `traverse` is defined and tested on a two-page store; the claim for arbitrary stores (which would need well-formedness of the store: `next` links acyclic, `first` reaches every page) is not proved.
- Model 4.2.4: "If ... multiple matching text sequences, then the selection SHOULD be treated as matching all of the matches" is the definition of `textQuoteMatches` (not a theorem); the agreement of Text Quote and Text Position selections of the same segment is tested on one example only.
- Model 3.2.5: the equivalence of Examples 6 and 7 is proved for those two examples (`example6_rewrites_to_example7`, `example6_graph_matches_example7`), not for all annotations with a `bodyValue`.
- Vocabulary Appendix E (CR exit criteria: round trip JSON-LD to graph and back without loss; ontology internally consistent for domains, ranges, inverses) is a criterion for implementations; neither the round trip nor consistency (satisfiability of the ontology) is proved. Only closure (`ontology_closed`) and the vocabulary comparison are.
- Agreement of `checkJson` and `checkGraph` is checked on the 44 examples and the negative tests that carry a graph clause, not proved in general.


## Observations

Earlier audit: no earlier audit covers this area, so every observation is new.

- **Observation 1.** Model 3.2.2 lists the class `Sound` ("Dataset, Image, Video, Sound, Text"); the context has no `Sound` but `"Audio": "dctypes:Sound"`, and Example 41 writes `"type": "Audio"`. Choice: `Sound` is accepted as a name of the model, the context term is `Audio` (`model_terms_missing_from_context`). Earlier audit: not present (new).
- **Observation 2.** Model 3.3.2: "email | Relationship | The email address associated with the agent, using the mailto: IRI scheme". The context defines `"email": "foaf:mbox"` with no `"@type": "@id"`, so `"email": "mailto:a@example.org"` becomes a literal, not an IRI; Vocabulary 3.2.19 shows `foaf:mbox <mailto:user1@example.org>`. Choice: `checkJson` reports `mbox:literal-value`; the table check is `relationships_not_coerced` (only `email` of 36 relationship keys). Earlier audit: new.
- **Observation 3.** Model 1.4: "The valid values for a Relationship are: a quoted string containing an IRI, an object that has the "id" property, or an array containing either of these". Examples 5, 9, 10, 15, 18 and others use objects without `id` as bodies (Textual Bodies, Choices, Specific Resources). Choice: the checker does not require `id` for those (3.2.4 says "MAY"); the literal reading is `relationshipValueLiteral`, with `relationship_literal_reading`. New.
- **Observation 4.** Model 4.2.7: "SVG Selectors MUST have exactly 1 type and the value MUST include SvgSelector". "exactly 1" and "include" disagree (every other selector says "the value MUST be"). Choice: exactly 1 type and it is SvgSelector, like the others. New.
- **Observation 5.** Model 3.2.1, 3.3.1, 3.3.7, 4.4, 4.3.1: "MAY have exactly 1" (processingLanguage, textDirection, modified, generated, canonical, sourceDateStart, sourceDateEnd). Choice: optional, and a second value is a violation (the model sometimes adds "and MUST NOT be more than 1", sometimes not). New.
- **Observation 6.** Model 3.3.6: "There MAY be at exactly 0 or more rights statements or licenses linked from each resource". Garbled; choice: any number, each an IRI. New.
- **Observation 7.** Model 5.1 and 5.2: the `type` rows say "Property"; every other table says "Relationship" for `type`. Choice: Relationship (`modelKeys`). New.
- **Observation 8.** Vocabulary 3.1.2: "as:OrderedCollection ... Required Predicates: as:first"; 3.1.3: "as:OrderedCollectionPage ... Required Predicates: as:next, as:items". Model 5.1: `first` only "A Collection that has a total number of Annotations greater than 0"; Model 5.2: `next` only "If the current page is not the last page". A last page, or an empty collection, cannot satisfy the vocabulary's REQUIRED lines. `oa:Choice`, a subclass of `as:OrderedCollection`, would inherit `as:first` too. Choice: the model's conditions in `checkJson`/`checkGraph`; the vocabulary's lines in `profileIssues`; they differ on Example 40's embedded page (`ex40_profile`). New.
- **Observation 9.** Model Example 40 (collection with embedded page, `total` 2): no `last` although "SHOULD have a reference to the IRI of the last page" and the embedded page has no `partOf` ("Each Page SHOULD have a exactly 1 partOf"). Also Examples 1 to 41 almost all lack `creator`, `created`, `motivation` (SHOULD exactly 1): see `should_counts`. New.
- **Observation 10.** Model Appendix D, Examples 42-44: the types `Composite`, `List`, `Independents` are not terms of the context (Vocabulary Appendix D says they "were consequently removed"), so under the published context they do not expand to `oa:` IRIs and the targets are Web Resources without `id` (violating 3.2.1). With the class written `oa:Composite` they are valid (`ex42p_must`). New.
- **Observation 11.** Context (live file) has `"reviewing": "oa:reviewing"` and `"assessing": "oa:assessing"`; Vocabulary Appendix A prints `reviewing` and no `assessing` although Section 2.3.1 defines `assessing` and F.5 says "Rename oa:reviewing to broader oa:assessing"; the ontology has no `oa:reviewing` (`appendix_a_vs_context`, `context_iris_not_in_ontology`). New.
- **Observation 12.** The ontology has no `oa:autoDirection`; Vocabulary 2.3.14 defines it and the context maps `auto` to it (`vocab_terms_not_in_ontology`). New.
- **Observation 13.** Vocabulary 2.1.6 Example 6: `oa:textDirection oa:ltr`. There is no `oa:ltr`; the individual is `oa:ltrDirection` (`no_oa_ltr`). New.
- **Observation 14.** Vocabulary 2.2.22, 2.2.23, D.3: the IRI line of `sourceDateEnd`, `sourceDateStart` is `http://www.w3.org/ns/oa#sourceDate`; that of `oa:List` is `http://www.w3.org/ns/oa#Independents` (`iri_line_mismatches`). New.
- **Observation 15.** Vocabulary 2.1.12: "Super Class Of: oa:FragmentSelector, oa:TextQuoteSelector, oa:TextPositionSelector, oa:DataPositionSelector, oa:SvgSelector" omits CssSelector, XPathSelector, RangeSelector; "Range Of: oa:hasSelector" omits hasStartSelector, hasEndSelector; 2.1.6 Direction has no "Range Of: oa:textDirection" (`selector_superclass_line`, `range_of_lines`). New.
- **Observation 16.** The vocabulary states `oa:TextualBody` equivalent to `as:Note`, `oa:hasScope` equivalent to `as:context`, `oa:processingLanguage` a sub-property of `dc:language`; the ontology states none of these (`vocab_not_in_ontology`). New.
- **Observation 17.** Vocabulary examples (Turtle): `dcterms:created "2015-11-18T12:00:00Z"`, `oa:sourceDate "2015-07-20T13:30:00Z"` (plain strings), `oa:start 4096`, `as:totalItems 42023`, `as:startIndex 0` (bare integers, `xsd:integer`) against Model 3.3.1 "The datetime MUST be a xsd:dateTime" and ranges `xsd:dateTime`, `xsd:nonNegativeInteger` (`vex_model_must`, `vex_ranges`). The JSON-LD context types these keys, so the graphs of the model's examples are well typed; the vocabulary's Turtle examples are not. New.
- **Observation 18.** Model 3.2.4 and Vocabulary 2.1.19: the Model says "SHOULD have the TextualBody class", the Vocabulary lists `rdf:type` as Recommended and `rdf:value` as Required, with no description line. Consistent; no choice needed. (Not a defect; recorded because the ontology comment of `oa:TextualBody` is empty.)
- **Observation 19.** Model 4.2.6: "The first byte is character position 0 ... The last character is not included"; start/end of a Data Position Selector have no "non-negative integer" requirement (Text Position has one). Choice: both non-negative, from the ontology range of `oa:start`/`oa:end`. New.
- **Observation 20.** Model Appendix A: seven selector columns; RangeSelector (4.2.8) has none, though it is a selector of the model. Choice: not in the table (`SelCol`). New.
- **Observation 21.** Model 3.2.1: `textDirection` "MAY have exactly 1 ... The value of the property MUST be one of the directions defined below (ltr, rtl, or auto)"; the Vocabulary calls the instances `ltrDirection`, `rtlDirection`, `autoDirection`. The JSON terms are `ltr`, `rtl`, `auto` in the context (`@vocab` coercion). Consistent via the context. Not a defect.
- **Observation 22.** Model 3.3.3: "The properties and class names MUST be prefixed in the JSON with schema:", but the context defines `"Audience": "schema:Audience"`, so `"type": "Audience"` is accepted by the context. Choice: only keys must be prefixed (JSON check `key-not-schema-prefixed`); types SHOULD be from schema.org. New.
- **Observation 23.** Model 3.3.1 says created/modified/generated MUST be `xsd:dateTime` with "Z": a value such as "2015-01-28T12:00:00+00:00" is a valid `xsd:dateTime` but not allowed; `sourceDate` (4.3.1) adds "in the xsd:dateTime format". Choice: lexical form `YYYY-MM-DDThh:mm:ss(.s+)?Z` only (`isUtcDateTime`). Not a defect.
- **Observation 24.** Model 3.3.1: "There SHOULD be exactly 1 created property for Annotation and Body, and MUST NOT be more than 1. The property MAY be associated with other resources." Unclear whether the maximum of 1 holds for a Target. Choice: for Annotation and Body only. New.
- **Observation 25.** Model 3.3.2: "Each agent SHOULD have exactly 1 nickname property, and MAY have 0." Choice: SHOULD exactly 1 (at most 1 as SHOULD). New.
- **Observation 26.** Model 5.2 `next`: "If the current page is not the last page in the Collection, it MUST have a reference ..." - a page cannot decide this from its own content. Choice: last page = `total ≤ startIndex + number of items` when the total is known (from the collection or the `partOf` object), otherwise "has no `next`" (so the clause is vacuous). New.
- **Observation 27.** Model 4.2.1: "Name | Fragment Specification" table gives `http://tools.ietf.org/rfc/rfc3236` etc. as IRIs; these `tools.ietf.org/rfc` URLs are not the canonical `https://www.rfc-editor.org` ones and `rfc3023` was obsoleted by RFC 7303. No choice needed; transcribed as printed. New (low importance).
