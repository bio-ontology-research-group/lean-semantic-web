# DCAT-AP 3.0 (DCAT Application Profile for data portals in Europe): Lean translation coverage

## Documents

- **DCAT-AP 3.0**, SEMIC Recommendation, "published at 2024-06-14" (status section), maintained by
  the SEMIC action of Interoperable Europe, https://semiceu.github.io/DCAT-AP/releases/3.0.0/
  (fetched 2026-12-12; saved as `src/index.html`, text `src/index.txt`). This is the document
  translated. A later release 3.0.1 exists (the earlier audit used its shapes); it was not
  translated.
- **The published SHACL shapes of the release**: the "new design where each constraint has got a
  unique identifier", `shacl/dcat-ap-SHACL.ttl` (saved as `src/shacl_dcat-ap-SHACL.ttl`), and the
  files of section "Validation of DCAT-AP": `html/shacl/shapes.ttl`, `range.ttl`,
  `mdr-vocabularies.shape.ttl`, `shapes_recommended.ttl`, `deprecateduris.ttl`, `imports.ttl`,
  `mdr_imports.ttl` (saved as `src/html_shacl_*.ttl`).
- **The 14 examples** of the appendix "Example Dataset Series", which the page loads by script from
  `html/examples/<id>.ttl` (saved under `src/examples/`), and the page script `html/example.js`
  that shows where they come from.
- The JSON-LD context `context/dcat-ap.jsonld` was saved; the document calls it "not normative"
  and it is not translated.
- No errata page exists for the release.
- Lean: `Owl2Verify/SemWeb/Full/DcatAp.lean` and the parts
  `Owl2Verify/SemWeb/Full/DcatAp/{Core,Profile,Conformance,Examples,ShaclNew,ShaclSplit,Checks}.lean`.
  DCAT itself is in `OrgDcat`, which is not imported; the DCAT inverse-property table (11 pairs)
  is copied from `OrgDcat/Dcat.lean` (`dcatInverseTable`).
- Scratch material (sources, the extraction and generation scripts, test files):
  `semweb-audit-scratch/full/dcat-ap/` (outside the repository). The data tables of `Profile`,
  `Examples`, `ShaclNew` and `ShaclSplit` are generated from the saved files by
  `scripts/extract_doc.py`, `scripts/gen_doc.py`, `scripts/gen_ex.py` and `scripts/gen_shacl2.py`
  (rdflib for Turtle).

## Summary

110 items: 67 full, 12 simplified, 10 parameter, 5 omitted, 16 informative. The 5 omitted items
are recommendations and judgements without a checkable condition (for example "intended to point to
a landing page at the original data provider", the Organization Ontology recommendation, the
dimension indication of Dataset Series, "SHOULD be unambiguously be transformable into RDF"); the
informative items are definitions, explanations, examples, encouragements, High Value Datasets
(another specification) and acknowledgments.

3,376 lines of Lean in 8 files (about 1,500 of them generated data: the 35 class entries, 131
property rows and 151 Quick Reference rows, the 14 examples, and the 726 shapes of the seven
shape files). 52 theorems and 44 examples, all proved by `decide`, `decide +kernel`, `rfl` or
short proofs; the main theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

The three most important limits, in plain words:

1. The controlled vocabularies (EU Named Authority Lists, IANA media types, Geonames, SPDX
   algorithms), the lexical forms of the XSD datatypes, regular expressions and BCP 47 language
   tags are external registries or specifications: they are parameters (`Vocab`, `Params`), with a
   small approximation used only to run the checks (`basicLexOK`, `simpleRegex`).
2. The document never says whether a class range ("Range: Agent") requires the value to be
   explicitly typed. Both readings are given (`RangeReading.explicit` is the reading of the
   published shapes, `open_` only requires an IRI or blank node), and the provider requirements
   are read literally as presence of the mandatory properties; two of them ("Data Services ...
   of Datasets in the Catalogue", "organisations involved") needed a reading of my own.
3. The SHACL validator covers exactly the SHACL Core components the DCAT-AP shapes use (targets
   by class, predicate and inverse paths, min/max count, node kind, datatype, class, node, or,
   hasValue, pattern, severity); `sh:closed` is always false in these files; nested shape
   references use 8 levels of fuel (the files nest at most 3). The kernel evaluates the shapes
   slowly, so the shapes are checked on small graphs and on Examples 1, 12 and 13 only.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, Introduction (Context, Scope, Revision history, Meeting minutes), Status, License | Background prose | - | informative | no formal content |
| Notes on alignment with DCAT 3 | "the term Dataset Series will be solely used for resources that are explicitly identified by the class Dataset Series" | `seriesWarnings`, `Graph.instancesOf` | full | all checks on series use explicit `rdf:type dcat:DatasetSeries` |
| Notes on alignment with DCAT 3 | Change list (10 items) | `alignment_changes`, `cvTable` | simplified | 8 items checked against the tables; the two "Adapted the definition" items change prose only |
| Conformance Statement | Provider 1: description of the Catalogue with its mandatory properties | `providerIssues`, `ProviderConforms`, `mandatoryIssues` | full | "catalogue missing" when there is none |
| Conformance Statement | Provider 2: mandatory properties of Catalogue Records, if provided | `providerIssues` | full | |
| Conformance Statement | Provider 3: Datasets in the Catalogue with their mandatory properties | `providerIssues`, `datasetsInCatalogue` | full | datasets in the catalogue = objects of `dcat:dataset` of a catalogue |
| Conformance Statement | Provider 4: Distributions, if any, of those Datasets | `providerIssues`, `distributionsInCatalogue` | full | |
| Conformance Statement | Provider 5: Data Services, if any, "of Datasets in the Catalogue" | `dataServicesInCatalogue` | simplified | my reading: services listed by the catalogue, serving one of its datasets, or access services of its distributions (Observation 6) |
| Conformance Statement | Provider 6: all organisations involved in the descriptions of Catalogue and Datasets, with the mandatory Agent properties | `agentsInvolved` | simplified | read as the values of the Agent-ranged rows (publisher, creator) of the catalogue and its datasets |
| Conformance Statement | Provider 7: publication requirements of the controlled vocabularies; the listed vocabularies MUST be used | `cvIssues`, `cvValueOK`, `ProviderConforms` | parameter | membership in a vocabulary is `Vocab.inVocab` |
| Conformance Statement | "Additional controlled vocabularies MAY be used"; recommended and optional properties "MAY be provided" | `ProviderConforms` | full | no condition, as stated |
| Conformance Statement | Receiver: process all classes and properties of the Quick Reference and all controlled vocabularies; "Processing" = accept and transparently provide | `Receiver`, `ReceiverConforms`, `usesOnlyProfile`, `identity_receiver_conforms`, `dropping_receiver_not_conforms` | simplified | "transparently provide" read as: every triple of an accepted profile graph is passed on; what applications do is not modelled, as the text says |
| Conformance Statement | Datasets of a Dataset Series, Checksums, Relationships, Concepts, Identifiers: mandatory properties not named by the provider requirements | `providerIssues`, `tableIssues` | simplified | provider conformance follows the text literally; the tables as constraints (`tableIssues`) cover all classes (Observation 1) |
| Terminology | Application Profile, Dataset, Data Portal | - | informative | definitions of terms; no requirement |
| Used Prefixes | 17 prefixes | `prefixes`, `expand`, `prefixes_count` | full | |
| Overview | "Any property that is mentioned in DCAT ... but not explicitly is listed DCAT-AP is considered an optional field" | `profileView` | full | optional = no condition |
| Overview | "Properties that are not explicitly listed ... have no conformance expectation ... DCAT-AP acts in this way as a filter" | `listedProps`, `profileView`, `view_ignores_unlisted`, `provider_ignores_unlisted`, `providerIssues_view` | full | proved: triples with unlisted predicates never change provider conformance |
| Overview | "DCAT-AP allows Catalogues of only Datasets, but also Catalogues of only Data Services" | example in `Examples` (service-only catalogue) | full | |
| Application profile diagram | Lists of main entities (13), supporting entities (22), datatypes (7) | `diagramMain`, `diagramSupporting`, `diagramDatatypes`, `diagram_lists_agree` | full | the UML figure itself is omitted (an image) |
| Main Entities | Reuse codes A, E, P | `Reuse`, `reuse_P_iff_no_dcat_link` | full | P exactly when the DCAT column has no link |
| Main Entities | Agent: 2 properties | `classEntries`, `propRows`, `rowsOf` | full | |
| Main Entities | Catalogue: 19 properties | `propRows` | full | |
| Main Entities | Catalogue Record: 9 properties | `propRows` | full | |
| Main Entities | Catalogued Resource: abstract, no properties | `classEntries`, `resourceSubclasses` | full | |
| Main Entities | Checksum: 2 properties | `propRows` | full | |
| Main Entities | Data Service: 16 properties, subclass of Catalogued Resource | `propRows`, `ClassEntry.subOfResource` | full | |
| Main Entities | Dataset: 36 properties, subclass of Catalogued Resource | `propRows` | full | |
| Main Entities | Dataset Series: 10 properties, subclass of Catalogued Resource | `propRows` | full | |
| Main Entities | Distribution: 24 properties | `propRows` | full | |
| Main Entities | Kind: no additional requirements | `classEntries` | full | |
| Main Entities | Licence Document: 1 property | `propRows` | full | |
| Main Entities | Location: 3 properties | `propRows` | full | |
| Main Entities | Relationship: 2 properties | `propRows` | full | cardinality `1..n` read as unbounded (Observation 4) |
| Supporting Entities | Activity, Attribution, Checksum Algorithm, Document, Frequency, Geometry, Legal Resource, Linguistic system, Literal, Media type, Media Type, Media Type or Extent, Policy, Provenance Statement, Resource, Rights statement, Role, Standard (no properties) | `classEntries`, `duplicate_class_iri` | full | two entries share `dct:MediaType` (Observation 3) |
| Supporting Entities | Concept (preferred label), Concept Scheme (title), Identifier (notation), Period of time (4 properties) | `propRows` | full | |
| Main and Supporting Entities | Definitions and usage notes as text | - | informative | prose; the usage notes with formal content are the rows below |
| Main and Supporting Entities | Cardinality column | `Card`, `parseCard`, `PropRow.cardinality`, `Card.sat`, `rowIssues`, `propRows_cards_parse` | full | every printed cardinality parses |
| Main and Supporting Entities | Range column | `RangeKind`, `rangeKindOf`, `rangeOK`, `RangeReading`, `propRows_anchors_resolve` | simplified | two readings of class ranges (Observation 5); datatype ranges use the lexical parameter |
| Main and Supporting Entities | The tables as constraints on every typed instance | `classIssues`, `tableIssues` | full | closed world, explicit typing |
| Datatypes | 7 datatypes; Temporal Literal = xsd:gYear, xsd:gYearMonth, xsd:date or xsd:dateTime | `datatypeEntries`, `temporalDatatypes`, `rangeOK` | full | |
| Datatypes | Lexical and value spaces of the XSD types | `Params.lexOK`, `basicLexOK` | parameter | delegated to XML Schema; `basicLexOK` is a lexical approximation |
| Agent (usage note) | "If the Agent is an organisation, the use of the Organization Ontology is recommended" | - | omitted | recommendation of a vocabulary, nothing to check |
| Catalogue (dataset, service) | "this property should be combined with the property service to implement an empty Catalogue check" | `emptyCatalogues` | full | also the `sh:or` of `shapes_recommended.ttl` |
| Catalogue (themes) | "It must have at least the value NAL:data-theme" | `themeTaxonomyIssues`, `theme_taxonomy_hasValue` | simplified | read as: when the property is used (Observation 7) |
| Catalogue Record (primary topic) | Range Catalogued Resource, "not the intend ... to require the explicit use of the class" | `rangeOK` (`resourceSubclasses`) | full | an instance of Dataset, Data Service or Dataset Series counts |
| Catalogued Resource (usage note) | "only subclasses should be used in a data exchange" | `abstractResourceUses` | full | |
| Data Service (conforms to) | "The standards referred here SHOULD describe the Data Service and not the data it serves" | - | omitted | judgement |
| Data Service, Dataset (landing page) | "intended to point to a landing page at the original ... provider" | - | omitted | judgement |
| Data Service (endpoint description), Dataset (other identifier), Distribution (access URL, checksum), Kind, Identifier, Location, Concept, Concept Scheme, Role (usage notes) | Explanations and examples | - | informative | explanations and examples; no requirement ("Role ... is a subclass of skos:Concept" is a statement about DCAT) |
| Legal Resource (usage note) | "the use is restricted to instances of this class that follow the (ELI) URI guidelines" | `legalResourceIssues` | parameter | every instance of eli:LegalResource must be an IRI accepted by the argument `eli` (the ELI URI guidelines are another document); the check uses the ELI base IRI as a test instance |
| "Can be repeated for parallel language versions" (many rows) | Repetition allowed | `Card.sat` | full | follows from the cardinalities |
| Dataset (usage note) | Properties of a series member "must be coherent with the associated Dataset Series" | `coverageIssues` | simplified | only the coverage guidelines have formal content |
| Dataset (type) | "A recommended controlled vocabulary data-type is foreseen" | `cvTable` (MAY row) | full | |
| Dataset Series (usage note) | "at least one Dataset should refer to a Dataset Series using the property in series" | `seriesWarnings`, `shapesTtl_paths` | full | `shapes.ttl` has the inverse-path warning |
| Dataset Series (description, frequency, modification date, release date, publisher) | Recommendation to indicate dimensions; "is not equal to" statements; publisher may differ | - | omitted | no constraint (the values need not coincide); Example 6 checks the frequency statement |
| Dataset Series (geographical, temporal coverage) | coverage of each dataset "should be part of" the series' coverage when it is a dimension | `coverageIssues` | parameter | containment `Vocab.within` and "is a dimension" are parameters |
| Distribution (compression, packaging format) | "SHOULD be expressed using a media type ... managed by IANA" | `mediaTypeIssues` | parameter | IANA membership is a parameter |
| Distribution (status) | "It MUST take one of the values Completed, Deprecated, Under Development, Withdrawn" | `statusLabels`, `statusIssues` | parameter | the concept-to-label map is `Vocab.statusLabel` |
| Controlled Vocabularies | Requirements for controlled vocabularies (7 SHOULD criteria) | `CvCriteria`, `CvCriteria.ok` | simplified | judgements recorded as fields; "relatively small number of terms (e.g. 10-25)" read as at most 25 |
| Controlled Vocabularies | Table of vocabularies that MUST be used (13 rows) | `cvTable`, `cvTable_counts`, `cv_pairs_in_tables` | full | the data; the use is the next row; `dcat:theme` for Catalogue has no row (Observation 11) |
| Controlled Vocabularies | Use of the MUST vocabularies | `cvIssues`, `cvValueOK` | parameter | |
| Controlled Vocabularies | Publisher: Corporate bodies NAL for European institutions; other vocabularies otherwise | `cvValueOK`, `Vocab.euInstitution` | parameter | |
| Controlled Vocabularies | Spatial: EU NALs for places in them, else Geonames | `cvValueOK`, `Vocab.inNal` | parameter | |
| Controlled Vocabularies | Access rights: "Use one of the following values (:PUBLIC, :RESTRICTED, :NON_PUBLIC)" | `accessRightValues`, `accessRightIssues` | simplified | concept IRI read as NAL IRI + `/` + code (Observation 8) |
| Controlled Vocabularies | Table of vocabularies that MAY be used (1 row) | `cvTable` | full | |
| Controlled Vocabularies | Other controlled vocabularies | - | informative | "implementers are encouraged to publish and to use further ... vocabularies": an encouragement without SHOULD, MUST or RECOMMENDED; no checkable condition |
| Legal information | Licences, rights, access rights in the context of legislation; NAL licence and local equivalences; consult DCAT guidelines | - | informative | advice; no property for the equivalence mapping is defined |
| Legal information | "only express legal information at the most concrete level of sharing, i.e. Distribution or Data Service" | `legal_information_level` | full | |
| Legal information | "DCAT-AP recommends to provide licence information" | `licence_recommended` | full | Recommended on Distribution, Optional on Data Service |
| Agent Roles | Publisher "still mandatory" for Catalogue, "strongly recommended" for Dataset | `publisher_levels` | full | the rest of the section is history and advice |
| Accessibility and Multilingual Aspects | Accessibility limited to format information; content negotiation; systems out of scope | - | informative | no formal content |
| Accessibility and Multilingual Aspects | "For free text, e.g. in the cases of titles, descriptions and keywords, the language tag is mandatory" | `freeTextProps`, `missingLanguageTags` | simplified | free text read as the three named properties (Observation 10) |
| Accessibility and Multilingual Aspects | Named entities: language tag optional | `missingLanguageTags` | full | no condition, as stated (only the free-text properties are checked) |
| Accessibility and Multilingual Aspects | BCP47 tags with the RFC 6497 "t" extension and field "t0"; example "en-t-es-t0-abcd" | `subtags`, `machineTranslated` | informative | the text says that BCP47 "allows the use of" the t extension and explains the example tag; no requirement; `subtags` and `machineTranslated` check the example |
| Accessibility and Multilingual Aspects | "All the occurrences of the property dct:language ... MUST have a URI as their object" | `languageNotUri` | full | |
| Usage guide on Datasets, Distributions and Data Services | "A distribution cannot exist without its dataset"; data service an entity in its own right | `orphanDistributions` | full | the rest of the section is conceptual guidance |
| Usage guide on Datasets, Distributions and Data Services | What to publish as a Distribution and what as a Data Service | - | informative | guidance on intent |
| Usage guide on Dataset Series | "the use of Dataset Series is optional" | `providerIssues` | full | no condition on series |
| Usage guide on Dataset Series | Avoid series with a single dataset; avoid series without dataset | `seriesWarnings` (guidelines 1, 2) | full | |
| Usage guide on Dataset Series | "recommended not to associate distributions with a Dataset Series" | `seriesWarnings` (guideline 3) | full | |
| Usage guide on Dataset Series | A Data Service serving a series: "the Dataset Series should also be considered as a DCAT-AP Dataset" | `seriesWarnings` (guideline 5) | full | mandatory Dataset properties checked on the series |
| Usage guide on Dataset Series | Nesting (series in series, dataset in several series) "to be handled with care" | `seriesWarnings` (guideline 4) | full | reported as warnings |
| Usage guide on Dataset Series | "apply the same metadata quality of Datasets to Dataset Series"; use next, previous, inSeries, last with series | `seriesWarnings`, `tableIssues` | simplified | quality is the Dataset Series table; the navigation properties are not required by any rule |
| Usage guide on Dataset Series | Members interpretable without the series; retracted "Dataset Member" notion; release data in titles | - | informative | guidance |
| High Value Datasets | Delegated to DCAT-AP-HVD | - | informative | a pointer to DCAT-AP-HVD, another specification; no requirement in this document |
| Support for implementation | JSON-LD context file ("not normative"); exchange format "SHOULD be unambiguously be transformable into RDF" | - | omitted | non-normative / judgement; the translation works on RDF graphs Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| Support for implementation | Identifiers | - | informative | guidance |
| Validation; Validation of DCAT-AP | Usage limitations of shapes; testbed | - | informative | informative |
| Validation of DCAT-AP | "Each constraint in this specification that could be converted into a SHACL expression has been included" | `shaclNew_cards_agree`, `shaclNew_complete`, `shaclNew_ranges_agree`, `shaclNew_doc_links`, `shapesTtl_card_diffs`, `shapesTtl_paths` | full | true for the new design (temporal datatypes aside, Observation 14); not for `shapes.ttl` (Observation 15) |
| Validation of DCAT-AP | "Class membership constraints are not present in the first file" | `shapesTtl_class_constraints` | full | four `sh:class` inside the `sh:or` of `:DcatResource_Shape` (Observation 17) |
| Validation of DCAT-AP | SHACL validation of the components used by the shapes | `Shape`, `shapeResults`, `validate`, `conforms`, `violations`, `focusNodes`, `isInstance`, `noConstraint_noResults` | full | SHACL 1.0 semantics for the used components; fuel 8; shapes with one IRI in several files are merged |
| Validation of DCAT-AP | `sh:pattern` (XPath regular expressions) | `Params.regex`, `simpleRegex` | parameter | `simpleRegex` covers `^ $ . *` and escapes, enough for the three patterns |
| Validation of DCAT-AP | New design `dcat-ap-SHACL.ttl` (342 shapes) | `shaclNew`, `shaclNew_count` | full | generated |
| Validation of DCAT-AP | `shapes.ttl` (155 shapes) | `shapesTtl` | full | generated; five uses of `sh:shape` kept in `ignored` (Observation 16) |
| Validation of DCAT-AP | `range.ttl` (97 shapes) | `rangeTtl` | full | generated |
| Validation of DCAT-AP | `mdr-vocabularies.shape.ttl` (62 shapes) | `mdrTtl`, `checksum_pattern_rejects_spdx`, `dataService_shape_targets_distribution`, `theme_taxonomy_hasValue`, `theme_every_value`, `geonames_warning_ex13` | full | generated; dataset metadata of the file (creators, licence) not kept |
| Validation of DCAT-AP | `shapes_recommended.ttl` (57 shapes) | `recommendedTtl`, `merge_narrows_temporal` | full | generated |
| Validation of DCAT-AP | `imports.ttl`, `mdr_imports.ttl` (owl:imports) | `importsTtlImports`, `mdrImportsTtlImports`, `imports_dcat2` | full | imported documents not fetched |
| Example Dataset Series | Examples 1-10 (Turtle) and what the text says about them | `ex01`-`ex10` and the examples after them | full | Example 7 and 9 disagree with their text (Observations 12, 13) |
| Example Dataset Series | Example 11 (modification date) | `ex11` | full | |
| Example Dataset Series | Second "Example 11" (new format) | `ex11b` | informative | an example of the document (examples state no requirement); `ex11b` is checked with the Turtle repair of Observation 9 |
| Example Dataset Series | Example 12 (live counts) | `ex12`, `shaclNew_ex12` | full | |
| Example Dataset Series | Example 13 (combined) | `ex13`, `geonames_warning_ex13` | informative | an example of the document (examples state no requirement); `ex13` is checked with the Turtle repair of Observation 9 |
| Inverse properties | DCAT-AP includes only the forward property of each DCAT inverse pair | `dcatInverseTable`, `no_inverse_listed`, `forward_listed`, `inverseUses` | full | DCAT table copied from `OrgDcat` |
| Quick Reference | 151 rows (class, property type, property) | `quickRef`, `quickRef_count`, `levelOf` | full | generated |
| Quick Reference | Meaning of mandatory, recommended, optional, deprecated for senders and receivers | `Level`, `Obligation`, `senderObligation`, `receiverObligation`, `senderMustProvide`, `recommendedIssues` | full | "if it is available" is a Boolean argument |
| Quick Reference | Agreement with the property tables | `quickRef_agrees_with_tables`, `quickRef_no_deprecated` | full | Mandatory exactly when minimum cardinality ≥ 1; no property is listed as Deprecated |
| Deprecated properties and classes | dct:hasVersion, dct:isVersionOf, owl:versionInfo replaced by dcat:hasVersion, dcat:isVersionOf, dcat:version | `deprecatedUris`, `deprecatedUses`, `newUri`, `replaceDeprecated`, `replaceDeprecated_clean`, `deprecated_replacements_listed` | full | |
| Deprecated properties and classes | "To identify these deprecations, a SHACL shape is provided" | `deprecatedTtl`, `deprecated_shapes_silent`, `deprecated_shapes_have_no_constraints`, `status_new_codelist_warned` | full | the shapes never report (Observation 19) |
| Acknowledgments | Contributors | - | informative | list of contributors |

## Validation

- **Examples of the document**: all 14 Turtle examples are transcribed (`ex01`-`ex13`, `ex11b`)
  and the statements of the text about them are checked in `Examples`: mandatory and recommended
  properties of Example 1; distinct titles (2); members (3, 10, 13); navigation `prev`/`last` (4);
  frequencies (5, 6); spatial coverage of the series (7, 8); release dates (9, 10); modification
  dates (11, second 11, 12); data service of Example 12; table issues of Example 13 under both
  range readings; provider requirement 1 failing on the fragment.
- **Constructed checks**: a conforming catalogue built around Example 1 (`exCatalogue_conforms`),
  the same catalogue without the agent name (requirement 6), the same catalogue with an unlisted
  triple (`provider_ignores_unlisted`), a catalogue of only a data service, multilingual rules,
  deprecated URIs, empty catalogue, theme taxonomy, access rights, orphan distributions.
- **Document against shapes**: `shaclNew_cards_agree` (131 rows), `shaclNew_complete`,
  `shaclNew_ranges_agree`, `shaclNew_doc_links` (every property shape's `rdfs:seeAlso` names a row
  with the same path); `shapesTtl_card_diffs`, `shapesTtl_paths`, `shapesTtl_class_constraints`.
- **Shapes on data**: new design on Examples 1 and 12 (`shaclNew_ex01`, `shaclNew_ex12`); mdr
  file on Example 13 (`geonames_warning_ex13`); the effects listed in Observations 16-24.
- **Earlier audit**: NVOCB-28 (`audit/semweb/newdefects/vocab2.md`) is reproduced against this
  model: a plain JSON-LD number for `dcat:spatialResolutionInMeters` (`xsd:double`) violates the
  DCAT-AP shapes, `xsd:decimal` does not (`spatialResolution_double`). NVOCB-26 notes that the
  DCAT-AP shapes require `foaf:primaryTopic` at least once on a record; here the table says `1`
  and both designs agree (`shaclNew_cards_agree`).
- **Machinery**: regex subset, lexical approximation, cardinality parsing, SHACL validator on
  small shapes graphs including merging and `rdfs:subClassOf` (`Core`, `Profile`).
- The SHACL Core test suite was not used: only the components needed by DCAT-AP are implemented.

## Stated claims not proved

- "Each constraint in this specification that could be converted into a SHACL expression has
  been included": checked for cardinalities and ranges against both shape designs; whether every
  *other* constraint of the prose could have been converted is a judgement and is not addressed.
- The usage notes' "is not equal to" statements on Dataset Series (frequency, modification date,
  release date) are not constraints and are only illustrated by the examples.
- Nothing is proved about the JSON-LD context or about the DCAT-AP-HVD annex.

## Observations

1. "Provide descriptions of Datasets in the Catalogue ... Distributions ... Data Services ...
   organisations" (Conformance Statement, provider requirements). The list does not mention
   Dataset Series, Checksum, Relationship, Identifier or Concept, which have mandatory properties
   in their tables. Choice: provider conformance follows the list literally; `tableIssues` applies
   all tables. Narrow (ambiguity).
2. "Example 11 - Bee population dataset series with modification date" and "Example 11 - Bee
   population available in new format" (appendix "Example Dataset Series"). Two examples carry the
   number 11. Choice: the second is `ex11b`. Narrow (example). None.
3. Class entries "Media type" ("A media type, e.g. the format of a computer file.") and "Media
   Type" ("A file format or physical medium.") (Supporting Entities) both have the IRI
   `dct:MediaType`; the new-design shapes likewise have `dct:mediaTypeShape` and
   `dct:MediaTypeShape`. Choice: both kept (`duplicate_class_iri`). Narrow (ambiguity).
4. Cardinalities "1..n" (Relationship, Concept, Concept Scheme) next to "1..*" elsewhere. Choice:
   `n` read as unbounded, which agrees with the shapes (`shaclNew_cards_agree`). None.
5. Range "Agent", "Location", "Resource" etc. (all property tables). The document does not say
   whether the value must be typed with the range class. The new-design shapes require it
   (`sh:class`), so an untyped Geonames IRI for `dct:spatial` or an untyped endpoint URL
   (`sh:class rdfs:Resource`) is a violation, also in the document's own examples
   (`shaclNew_ex12`). Choice: both readings (`RangeReading`). Narrow (ambiguity, schema).
6. "Provide descriptions of Data Services, if any, of Datasets in the Catalogue" (provider
   requirement 5). A data service is not "of" a dataset in DCAT; it serves datasets, is listed by a
   catalogue, or is the access service of a distribution. Choice: all three. Narrow (ambiguity).
7. "It must have at least the value NAL:data-theme" (Catalogue, themes; cardinality 0..*,
   Recommended). Choice: "when the property is used". The mdr shape uses `sh:hasValue` without
   `sh:minCount`, and `sh:hasValue` also reports an empty value set, so every catalogue without
   the property gets a warning (`theme_taxonomy_hasValue`). Narrow (schema).
8. "Use one of the following values (:PUBLIC, :RESTRICTED, :NON_PUBLIC)" (controlled vocabularies,
   access rights). The prefix `:` is not defined. Choice: NAL IRI + `/` + code. Narrow (ambiguity).
9. `example-dist:BeePopulation2023/biojson a dcat:Distribution .` (second Example 11 and Example
   13). `/` is not allowed in a Turtle prefixed name, so the files do not parse; and the same files
   write the object as `<example-dist:BeePopulation2023/biojson>` (an absolute IRI with scheme
   `example-dist`), which even with escaping would not be the expansion of the prefixed name.
   `<example-api:EA-API-Platform>` is similar. Choice: read as the angle-bracket IRI. Narrow
   (example).
10. "For free text, e.g. in the cases of titles, descriptions and keywords, the language tag is
    mandatory" (Multilingual Aspects). "e.g." leaves the set of free-text properties open, and the
    shapes check no language tag. Choice: the three named properties. Narrow (ambiguity).
11. Table "Controlled vocabularies to be used": `dcat:theme` "Used for Class: Dataset, Data
    Service, Catalogue", but Catalogue has no `dcat:theme` row (it has `dcat:themeTaxonomy`)
    (`cv_pairs_in_tables`). Choice: the row is kept as written; it has no effect on catalogues
    without the property. Narrow (schema).
12. Geonames IRIs appear in three forms: the table links `http://sws.geonames.org/`, the mdr shape
    requires `^https://sws.geonames.org`, and the examples use both `https://sws.geonames.org/...`
    and `https://www.geonames.org/...`. Example 7 gives the series `https://www.geonames.org/734077`
    and its dataset `https://sws.geonames.org/734077` for the same place, so under IRI identity the
    dataset's coverage is not part of the series' coverage, against the text; and Example 13's
    `www` IRIs get mdr warnings (`geonames_warning_ex13`). Choice: IRI identity. Narrow (example,
    schema).
13. "the Dataset BeePopulation2022 was first issued on 2022-04-01 while shortly after, the Dataset
    Series was created" (Example 9). The Turtle gives the dataset 2022-03-01 and the series
    2022-04-01. Choice: the Turtle. Narrow (example).
14. Temporal Literal: "typed using the appropriate XML Schema datatype (xsd:gYear, xsd:gYearMonth,
    xsd:date, or xsd:dateTime)" (Datatypes). The new-design shapes check only `sh:nodeKind
    sh:Literal` for these rows (`shaclNew_ranges_agree`). Choice: noted. Narrow (schema).
15. "Lift the max cardinality for property application profile for Catalogue Record" (change
    list); the table gives `0..*`, but `shapes.ttl` keeps `sh:maxCount 1`; `shapes.ttl` also lacks
    the minimum of Identifier notation (`1`) and constrains the deprecated `dct:hasVersion` instead
    of `dcat:hasVersion` (`shapesTtl_card_diffs`, `shapesTtl_paths`). The new design agrees with the
    tables. Choice: noted. Narrow (schema).
16. `sh:shape :DateOrDateTimeDataType_Shape` (`shapes.ttl`, five property shapes: Catalogue Record
    modified, Dataset issued and modified, Period of time start and end date). `sh:shape` is not a
    SHACL term; SHACL processors ignore it, so these temporal values are not checked
    (`shapesTtl_ignored` and the example after it). Choice: kept in `ignored`, with no effect.
    Narrow (schema).
17. "Class membership constraints are not present in the first file. These are collected in the
    second file." (Validation of DCAT-AP). `shapes.ttl` contains four `sh:class` constraints, inside
    the `sh:or` of `:DcatResource_Shape` (`shapesTtl_class_constraints`). Narrow (schema).
18. `:DateOrDateTimeDataType_Shape` is defined in `shapes.ttl` with four datatypes and, with the same
    IRI, in `shapes_recommended.ttl` with two. Loaded together the shapes graph has both `sh:or`
    lists and rejects `xsd:gYear` and `xsd:gYearMonth`, which the Datatypes table allows
    (`merge_narrows_temporal`). Narrow (schema).
19. "To identify these deprecations, a SHACL shape is provided" (Deprecated properties and
    classes). The property shapes of `deprecateduris.ttl` for `dct:hasVersion`, `dct:isVersionOf`,
    `owl:versionInfo`, `dcat:isVersionOf` and the schema.org dates have only `sh:path`,
    `sh:severity` and `sh:message`: without a constraint parameter they produce no result, so the
    deprecations are never reported (`deprecated_shapes_silent`, `noConstraint_noResults`).
    Narrow (schema).
20. `:ChecksumAlgorithmRestriction` has `sh:pattern "^https://spdx.org/rdf/terms"`, while the
    document's prefix is `spdx: http://spdx.org/rdf/terms#` and the table links the algorithm list at
    `https://spdx.org/rdf/terms/#d4e2129`. Every algorithm in the `spdx` namespace fails the pattern
    (`checksum_pattern_rejects_spdx`). Narrow (schema).
21. `:DataService_ShapeCV` (access rights, "Access Rights Named Authority List") has
    `sh:targetClass dcat:Distribution`: access rights of data services are never checked, and
    distributions, which have no access-rights row, are (`dataService_shape_targets_distribution`).
    Narrow (schema).
22. `imports.ttl` imports `https://www.w3.org/ns/dcat2.ttl`, the DCAT 2 vocabulary, for a profile of
    DCAT 3 (`imports_dcat2`). Narrow (schema).
23. `deprecateduris.ttl` redefines `:Distribution_ShapeCV` (same IRI as in the mdr file) with a
    warning unless `adms:status` is in the ADMS status scheme. Loaded with the mdr file, a status
    from the EU Distribution Status NAL, which the table requires, is warned about
    (`status_new_codelist_warned`). Narrow (schema).
24. Dataset theme in the mdr file: "Multiple themes can be used but at least one concept of
    <http://publications.europa.eu/resource/authority/data-theme> should be present"
    (`sh:description`), but `sh:node` constrains every value, so any additional theme from another
    scheme is warned about (`theme_every_value`). Narrow (schema).
25. "This class Catalogued Record is an abstract class for DCAT-AP" (usage note of Catalogued
    Resource). "Catalogued Record" is not a class of the document. Choice: read as Catalogued
    Resource. Narrow (ambiguity). None.

None of the observations was in the earlier audit (which had no DCAT-AP module); NVOCB-28 and
NVOCB-26 of `audit/semweb/newdefects/vocab2.md` concern DCAT and are restated in Validation.
