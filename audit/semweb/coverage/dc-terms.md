# DCMI Metadata Terms, DCMI Abstract Model and FOAF 0.99: Lean translation coverage

## Documents

- **DCMI Metadata Terms**, DCMI Recommendation, dated version 2020-01-20
  (https://www.dublincore.org/specifications/dublin-core/dcmi-terms/2020-01-20/). This is the
  document translated. The live page (https://www.dublincore.org/specifications/dublin-core/dcmi-terms/,
  built 2026-12-03) was also saved and compared; it differs only in the places named in the
  observations.
- **Published RDF schemas** of 2020-01-20: `dublin_core_terms.ttl` (and the identical
  RDF/XML), `dublin_core_elements.ttl`, `dublin_core_type.ttl`, and the `/dcam/` schema; and
  the current `/terms/` schema served on 2026-12-11 (only its `rdfs:subPropertyOf` triples are
  used).
- **DCMI Abstract Model**, DCMI Recommendation, 2007-06-04
  (https://www.dublincore.org/specifications/dublin-core/abstract-model/2007-06-04/), Sections 2-4
  and 7 (the parts the terms document relies on).
- **FOAF Vocabulary Specification 0.99**, Namespace Document, 14 January 2014 - Paddington Edition
  (http://xmlns.com/foaf/spec/), with its RDF/OWL file `index.rdf` (served 2026-12-11).
- **ODRL Formal Semantics**, W3C ODRL Community Group report, unofficial editor's draft (undated;
  fetched 2026-12-11; it still contains the text "ODL VERSION TO BE DELETED"). Not reached.

Saved copies and the scripts used: `semweb-audit-scratch/full/dc-terms/` (outside the repository).

## Summary

40 items: 28 full, 6 simplified, 2 parameter, 2 omitted (one of them "omitted: not reached"), 2 informative.
7,155 lines of Lean in 19 files (`Owl2Verify/SemWeb/Full/DcTerms.lean` and
`Owl2Verify/SemWeb/Full/DcTerms/*.lean`; 4,832 of them are generated data tables).
96 theorems and 3 examples.

Three most important limits:

1. Long texts (labels, definitions, comments, notes) are compared only for exact identity
   (by `rfl`); the 41 slots that differ only by Markdown links or double spaces were compared
   by an independent script, not in Lean, because the Lean kernel cannot process long strings
   at acceptable cost.
2. The RDF semantics of the schemas is a fragment: sub-property, sub-class, domain, range, the
   OWL equivalence, inverse, disjointness and (inverse) functional conditions, with literals as
   opaque objects. There are no datatype rules, no axiomatic RDF/RDFS triples, and no
   reasoning about literal values.
3. The Abstract Model's own formal semantics is given there by reference to RDF and the
   DCMI RDF encoding; only the parts the terms document uses (resource model, description sets,
   vocabulary conditions of 2.3, Table 1) are translated, and ODRL was not reached.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Terms 1 | Namespaces, statement that dc:date has no formal range and dcterms:date a range "literal" | `secNamespace`, `html_uris_expand`, `date_ranges` | full | |
| Terms 1 | The 15 elements "mirrored in the /terms/ namespace" | `fifteen_mirrored`, `fifteen_same_labels`, `fifteen_same_definitions` | full | two definitions differ (creator, subject), stated |
| Terms 1 | URI printed for dcterms:date | `intro_date_uri_typo` | full | observation 4 |
| Terms 2 | 55 properties in /terms/, every row | `HtmlProps` (`t_*`), `section2Terms` | full | data, one record per term |
| Terms 3 | 15 properties in /elements/1.1/ | `HtmlProps` (`e_*`), `elements_informal` | full | |
| Terms 4 | 9 vocabulary encoding schemes | `HtmlOther` (`v_*`) | full | |
| Terms 5 | 12 syntax encoding schemes | `HtmlOther` (`s_*`) | full | |
| Terms 6 | 22 classes, sub-class rows | `HtmlOther` (`c_*`), `subclass_edges` | full | |
| Terms 7 | 12 DCMI types, "Member Of" rows | `HtmlOther` (`ty_*`), `dcmitype_members` | full | |
| Terms 8 | 4 DCAM terms | `HtmlOther` (`am_*`) | full | |
| Terms 2-8 | Section counts, IRIs unique, types per section | `section_counts`, `html_iris_nodup`, `types_by_section` | full | |
| Terms 2-8 | References between terms resolve | `dangling_refs`, `rangeIncludes_datatypes` | full | observations 2, 3 |
| Terms 1 | Literal range rule ("formal range of literal") | `literalRanged`, `literal_ranged_list`, `violation_inconsistent` | full | in the Abstract Model reading |
| Terms 2 | "intended to be used with non-literal values" (13 properties) | `intendedNonLiteral`, `nonLiteral_note_present`, `nonLiteralNoteFindings` | simplified | soft note: a finding, not an inconsistency; absence from other comments checked by script |
| Terms 2 | Literal fallback ("a literal value ... may be provided") | `literalFallback`, `literal_fallback_unconstrained` | informative | A permission (MAY); the list of properties and the check that no formal range forbids it are kept as data. |
| Terms 1-2 | Literal and non-literal rules do not conflict | `literal_rules_coherent` | full | |
| Schemas | 2020 schemas as data (terms, elements, type, dcam) | `SchemaTerms1/2`, `SchemaOther`, `schema_counts` | full | 841 triples |
| Schemas | Current /terms/ sub-property triples | `currentTermsSubPropertyOf`, `schemaCurrent` | simplified | only the 81 triples that differ from 2020 are taken |
| Compare | IRI-valued slots, page against 2020 schemas | `iriDisagreements`, `iri_slots_2020` | full | observation 1 |
| Compare | IRI-valued slots, page against current schemas | `iri_slots_current` | full | no difference |
| Compare | Label and Definition slots | `labels_agree_*`, `definitions_agree_*` | full | exact identity |
| Compare | Comment and Note slots | `comments_agree_*`, `note_and_comment_presence` | simplified | 26 comments and 15 notes differ only by Markdown or spaces; checked by script |
| Compare | Slots only in schemas (isDefinedBy, issued, namespace subjects) | `schema_only_slots`, `schema_extra_subjects` | full | |
| RDFS reading | Semantics of the schema vocabulary, sound closure | `Rdfs` (`Conds`, `Model`, `Entails`, `closure_sound`, `entails_of_closure`) | simplified | fragment, see limit 2 |
| RDFS reading | Model of closed graphs; non-entailment | `herbrand_model`, `not_entails_of_closed` | full | |
| RDFS reading | Entailments with current schemas; failure with 2020 schemas | `current_entailments`, `current_entails_dc_creator`, `schema2020_not_entails_dc_creator` | full | |
| Terms 8 | domainIncludes / rangeIncludes carry no condition | `rangeIncludes_no_effect` | full | |
| DCAM 2.1 | Resource model | `Literal`, `Value`, `PropertyValuePair`, `DescribedResource` | full | |
| DCAM 2.2 | Description set model | `ValueString`, `ValueSurrogate`, `Statement`, `Description`, `DescriptionSet`, `DescriptionSet.wf` | full | |
| DCAM 2.2 | Valid language tags (RFC 4646) | `LangTagValid` | parameter | |
| DCAM 2.3 | Vocabulary model: domain, range, sub-class, sub-property, SES, member of | `Vocabulary`, `Conds2_3`, `SatDescriptionSet`, `ConsistentWith` | simplified | truth conditions are this translation's reading; observation 10 |
| DCAM 3-4 | Painting example; literal / non-literal value examples | `paintingSet`, `painting_checks`, `section4Examples`, `section4_nonliteral_count` | full | |
| DCAM 7 | Table 1 (RDF terms), Table 2, Terminology | `table1`, `table1_agrees`, `table2`, `terminology_iri_differs` | full | observation 6 |
| DCAM / DCRDF | Encoding of description sets as RDF (rdf:value, dcam:memberOf) | `DescriptionSet.toGraph` | simplified | DCRDF itself not translated |
| DCAM | Statements that the formal semantics are those of RDF | none | omitted | covered only through the RDFS fragment |
| FOAF | RDF/OWL file (633 triples) and the 75 terms of the HTML tables | `FoafRdf1/2`, `FoafHtml`, `foaf_counts` | full | |
| FOAF | Slot comparison (type, label, comment, status, domain, range, sub-class, disjoint, FP, IFP, "Properties include", "Used with", "Has Subclass"); status; flags; prose claims; example; IFP merge; disjointness | `foaf_html_vs_rdf`, `foaf_labels_agree`, `foaf_comments_agree`, `foaf_status_counts`, `foaf_flags`, `foaf_prose_in_rdf`, `danbri_depicts`, `mbox_identifies`, `person_and_organization_inconsistent`, `person_document_not_disjoint` | full | 4 comments with double spaces left to the script |
| FOAF | `mbox_sha1sum`: SHA1 of a `mailto:` identifier without trailing whitespace | `IsMboxSha1sum`, `mailtoIdentifierOk`, `mboxSha1sum_unique`, `mboxSha1sum_identifies` | parameter | SHA1 (FIPS 180) is the argument `sha1`. |
| FOAF | Prose without formal content (social and privacy guidance, remarks on generic OWL tools, code-example pointers) | none | informative | No BCP 14 keyword occurs in the FOAF text; the text gives advice and examples. |
| ODRL | Formal Semantics (rules, constraints, duties, policy states) | none | omitted: not reached | |

## Validation

- Every expected value comes from the document text: counts per section, lists of properties
  (sub-property rows, literal ranges, the 13 non-literal notes, the 12 inverse-functional and 4
  functional FOAF properties, status counts), and the quoted sentences.
- The term data and the schema data were extracted by two separate parsers (HTML and Turtle /
  RDF-XML) and compared in Lean (`iri_slots_2020`, `iri_slots_current`, `labels_agree_*`,
  `definitions_agree_*`, `comments_agree_*`, `foaf_html_vs_rdf`). An independent Python diff of
  the same files found the same differences.
- Non-entailment is proved with an explicit countermodel (`herbrand_model`), not by failure to
  derive.
- Checks: `decide +kernel` (each under about a minute) and `rfl` for exact text identity.
- `#print axioms` for `main_results`, `herbrand_model`, `violation_inconsistent`,
  `person_and_organization_inconsistent`, `mbox_identifies`, `foaf_html_vs_rdf`,
  `comments_agree_2`, `literal_rules_coherent`, `danbri_depicts`, `painting_checks` (run from a
  scratch file outside the repository): only `propext`, `Classical.choice` and `Quot.sound`
  (some use fewer or none).

## Stated claims not proved

- That no other /terms/ comment contains the non-literal note (checked by script only).
- That the 41 text slots excluded from the exact comparison agree after removing Markdown and
  extra spaces (checked by script only).
- The Abstract Model's statement that its semantics coincides with RDF semantics through the
  DCMI RDF encoding.
- FOAF: that `mbox_sha1sum` values identify one Person (needs SHA1 to be collision free; stated as the hypothesis `nocollide` of `mboxSha1sum_identifies`).

## Observations

1. "Subproperty of" (Terms, Sections 2, every refining property). The page lists 81
   sub-property pairs for 48 /terms/ properties; the 2020-01-20 Turtle and RDF/XML files contain
   no `rdfs:subPropertyOf` triple. The current file has exactly these 81 triples. Choice: both
   schema sets are modelled, and `schema2020_not_entails_dc_creator` shows the effect (with the
   dated files `dcterms:creator` does not entail `dc:creator`). Rating: narrow (schema file;
   fixed in the current file).
2. "Range Includes http://purl.org/dc/terms/MediaType http://purl.org/dc/terms/Extent"
   (Terms 2.25, format). No term `dcterms:Extent` is defined (there are the class
   `MediaTypeOrExtent`, the class `SizeOrDuration` and the property `extent`). Choice: kept as
   printed; `dangling_refs` shows it is the only unresolved reference. Rating: possible defect in
   normative text.
3. "Range Includes ... http://purl.org/dc/terms/Period ..." (Terms 2.12, coverage). `Period` is
   a syntax encoding scheme (an `rdfs:Datatype`), while the other two values are classes, and the
   class of periods is `PeriodOfTime`. Choice: kept as printed (`rangeIncludes_datatypes`). Rating:
   possible defect in normative text (or ambiguity).
4. "a corresponding dcterms:date (http://purl.org/terms/date)" (Terms 1, dated version). The
   URI lacks "/dc"; the live page prints http://purl.org/dc/terms/date. Choice: recorded
   (`intro_date_uri_typo`). Rating: narrow.
5. "See" links of ISO3166, memberOf and VocabularyEncodingScheme differ between the dated and
   live pages (the DCAM link points to abstract-model/2007-06-04/ against
   2007/06/04/abstract-model/). Choice: the dated version is used. Rating: narrow.
6. "http://www.w3.org/2000/01/rdf-schema#SubPropertyOf" (DCAM 7, Terminology). The RDF Schema
   term is `subPropertyOf` with a small s. Choice: Table 1 is used
   (`terminology_iri_differs`). Rating: narrow.
7. FOAF `index.rdf`: `foaf:familyName` and `foaf:family_name` each state
   `rdfs:domain foaf:Person` twice. Choice: duplicates kept as data
   (`foaf_duplicate_domain`). Rating: narrow (ontology file).
8. FOAF HTML tables show no "Range" row for the 22 properties whose RDF range is `rdfs:Literal`.
   Choice: these are the only differences allowed in `foaf_html_vs_rdf`. Rating: narrow.
9. The /terms/ schema states `dcterms:creator owl:equivalentProperty foaf:maker`, and the
   dcterms:creator Comment says "If this is not possible or feasible, a literal value that
   identifies the creator may be provided". With `foaf:maker` range `foaf:Agent`, a literal creator value would
   have to be an Agent. Choice: noted, not modelled further. Rating: narrow (cross-vocabulary).
10. "A value surrogate is either a literal value surrogate or a non-literal value surrogate"
    (DCAM 2.2). Choice: the two are exclusive and a non-literal value is not a literal, which
    gives the formal content of a "literal" range (`violation_inconsistent`). Rating: none
    (reading made).
11. "with a formal range of 'literal'" (Terms 1). Under RDF Schema alone `rdfs:range
    rdfs:Literal` does not exclude an IRI value (`title_iri_rdfs_consistent`), while under the
    Abstract Model reading the same statement is inconsistent (`title_iri_dcam_inconsistent`).
    Choice: both readings are given. Rating: narrow (ambiguity).
12. ODRL Formal Semantics is an unfinished Community Group draft (it contains "ODL VERSION TO
    BE DELETED"). Choice: not reached. Rating: none.
