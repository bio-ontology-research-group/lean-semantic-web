# Schema.org data model (with conformance, extension mechanism and core data types): Lean translation coverage

## Documents

Schema.org is a community standard, not a W3C Recommendation. The site pages carry the note "You
are viewing the development version of Schema.org"; all were fetched on 2026-12-12 and show
"Schema.org V30.1 | 2026-09-16". The saved copies are what was translated.

- **Data model** (main document), https://schema.org/docs/datamodel.html, saved as
  `semweb-audit-scratch/full/schema-org/src/datamodel.html` (plain-text copy `.html.txt`).
- **Schema.org extensions** (extension mechanism, linked from the Conformance section),
  https://schema.org/docs/extension.html, saved as `src/extension.html`.
- **Schemas** (sections, pending, meta, attic, external extensions; linked as "Schemas"),
  https://schema.org/docs/schemas.html, saved as `src/schemas.html`; the meta-section page
  https://schema.org/docs/meta.home.html, saved as `src/meta.home.html`.
- **Schema.org for Developers** (machine-readable files; the OWL mapping of
  `domainIncludes`/`rangeIncludes`; http/https), https://schema.org/docs/developers.html, saved
  as `src/developers.html`.
- **Vocabulary file** `schemaorg-current-https.ttl` (V30.1), from
  https://schema.org/version/latest/schemaorg-current-https.ttl, saved as
  `src/schemaorg-current-https.ttl`, and the term pages of the meta-level terms and core data
  types (DataType, Boolean, True, False, Text, URL, Number, Integer, Float, Date, DateTime, Time,
  CssSelectorType, XPathType, PronounceableText, Enumeration, Thing, Intangible,
  StructuredValue, Role, Class, Property, domainIncludes, rangeIncludes, inverseOf,
  supersededBy, additionalType), saved under `src/terms/`.
- Fetched but not translated: `howwework.html` (process; only linked for "amend existing
  definitions incrementally"). The superseded extension documents (2011-2014, 2014-2018) were
  not fetched.

As the task asked, the vocabulary is not translated term by term. A fragment of 140 terms
(meta-level terms, all core data types, and the terms the worked examples need, with their
super-classes and the classes in their domains and ranges) is generated from the Turtle file by
`semweb-audit-scratch/full/schema-org/tools/gen.py` into `SchemaOrg/Vocab.lean`. One statement
whose object lies outside the fragment was dropped by the generator; `itemOffered` was then added
so that no inverse pair is cut. No other `Owl2Verify/SemWeb/Full/` module is imported; a
three-line `stripPrefix` on character lists is defined in both `RdfaLite.lean` and
`Extension.lean`.

## Summary

72 items in the inventory: 38 full, 8 simplified, 6 parameter, 0 omitted, 20 informative.
2,522 lines of Lean in 8 files (`Owl2Verify/SemWeb/Full/SchemaOrg.lean` and
`Owl2Verify/SemWeb/Full/SchemaOrg/*.lean`; 736 of them are the generated vocabulary fragment).
65 theorems and 37 examples. There is no earlier fragment module or audit report for Schema.org,
so every observation below is new.

Three most important limits:

1. The vocabulary itself (826 types, 1,540 properties) is not translated; the checks run on a
   140-term fragment. Statements about the whole vocabulary (counts, "all of Schema.org can be
   used with RDFa Lite") are not checked.
2. The data model text is mostly guidance ("closer to 'guidelines' than to formal rules"). The
   checks are therefore a modelling of it: a strict reading of `domainIncludes`/`rangeIncludes`
   and a lenient reading with the Conformance relaxations, both producing warnings only. Where
   the text is silent (lexical forms of Boolean, Number, Date; whether an IRI counts as a URL;
   how a Role node meets domain expectations) a choice was made and is named.
3. Syntax is outside the model: JSON-LD, Microdata and RDFa are not parsed. The JSON-LD
   example is turned into triples by hand, and the RDFa Lite mapping works on a small element
   tree with a plain reading of the attributes the section uses.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Data model | Types in a multiple-inheritance hierarchy | `Schema.types`, `Schema.subClassOf`, `Schema.supers`, `Schema.isSubTypeOf`, `closure`, `Reach`, `closure_sound`, `isSubTypeOf_sound` | full | closure by fuel (number of edges + 1); soundness proved, completeness not |
| Data model | Each property has one or more domains; "may be used for instances of any of these types" | `Schema.domainsOf`, `domainOk`, `domainOk_iff` | full | no declared domain = no expectation |
| Data model | One or more ranges; values "should be instances of at least one of these types" | `Schema.rangesOf`, `objExpected`, `rangeOk` | full | |
| Data model | Multiple domains/ranges chosen over single ones (artificial types) | `RdfsDomainSat`, `rdfs_domains_intersect`, `Ex.rdfs_reading_fax` | full | the RDFS (conjunctive) reading shown to force intersection types |
| Data model | Reflection with Class, Property, domainIncludes, rangeIncludes | `Schema.toGraph`, `Schema.ofGraph`, `frag_roundtrip`, `reflection_meta` | full | |
| Data model | Data model "derived from RDF Schema" | `Interp`, `SubClassSat`, `RdfsRangeSat` | informative | states the origin of the model; no requirement |
| Data model | Canonical machine representation is RDF/Turtle | none | informative | states a fact about the published vocabulary; Turtle parsing belongs to another specification |
| Data model | Not a global ontology; used alongside other vocabularies | `checked` | informative | states the intent of the vocabulary; no requirement |
| Multiple Values | Any property may have several values; an unordered set | `Graph`, `Graph.values`, `Graph.mem_values`, `Graph.Equiv`, `Graph.values_equiv` | full | order-independence of the whole check only shown on one example |
| Multiple Values | RDF Lists with rdf:first / rdf:rest | `Graph.listElems`, `Graph.encodeList` | full | malformed lists (several firsts/rests, cycles) are not lists |
| Multiple Values | RDF Containers rdf:Seq, rdf:Bag, rdf:Alt | `Graph.containerElems`, `Graph.collectionElems` | full | Seq, Bag and Alt elements are collected; "typically only one is chosen" for Alt states no requirement, so every element is checked (observation 9) |
| Multiple Values | Parsers need not support collections; when they do, the range applies to the elements | `Config.supportsCollections`, `valueOk` | full | nested collections are not unfolded |
| Multiple Values | HowToStep case ("each element in that list is expected to conform to HowToStep") | `Ex.howto_steps_ok`, `Ex.howto_person`, `Ex.howto_blank_person` | full | |
| Multiple Values | Validator shows "List", "Bag", "Seq", "Alt" markers | none | informative | text describes the output of a specific tool, no requirement |
| Multiple Values | Example: ordered list in JSON-LD (Recipe) | `Ex.recipe`, `Ex.recipe_list_decodes`, `Ex.recipe_ok_with_collections`, `Ex.recipe_without_collections` | informative | an example; the checks use a hand-made triple version of it |
| Conformance | Properties expected to be used with new types | `domainOk`, `Finding.unexpectedDomain`, `referenceChecker` | informative | "We expect ..." states an expectation, no requirement; the domain check is `domainOk` |
| Conformance | Text string where a Person/Place/Organization/other Thing is expected is accepted | `relaxedOk`, `Ex.text_for_person` | full | |
| Conformance | Role and URL "can be used with all properties" | `relaxedOk`, `domainOkMode`, `Ex.url_everywhere`, `Ex.role_everywhere` | informative | a permission ("can be used"); the choices made are in observation 8 |
| Notes for toolmakers | Tools may check application patterns, formats, extra hints | `Checker` (any `run`) | parameter | open-ended by design |
| Notes for toolmakers | Checkers "are not obliged to treat unexpected structures as errors" | `Severity`, `Checker.Flexible`, `referenceChecker_flexible`, `no_errors` | informative | a permission; `Checker.Flexible` and `no_errors` show the strongest reading |
| Notes for toolmakers | Properties from several independent types; types useful but not required | `Ex.book_and_product`, `Ex.untyped_warning` | full | |
| Notes for toolmakers | Type/property associations are guidelines (Volcano fax numbers, Country opening hours) | `Ex.volcano_fax_country_hours` | full | |
| Conformance | Definitions amended incrementally; schemas evolve | none | informative | process statement, no requirement |
| Mapping to RDFa Lite | itemprop is replaced with property | `RdfaLite.rewriteAttr` | full | |
| Mapping to RDFa Lite | itemscope is dropped | `RdfaLite.rewriteAttr` | full | |
| Mapping to RDFa Lite | itemtype is replaced with typeof | `RdfaLite.rewriteAttr`, `RdfaLite.shorten` | simplified | value made relative to the vocabulary, as the sample shows (observation 2) |
| Mapping to RDFa Lite | vocab="https://schema.org/" added to an enclosing tag | `RdfaLite.addVocab`, `RdfaLite.toRdfaLite` | full | added to the outermost element given |
| Mapping to RDFa Lite | Product sample; RDFa Lite "almost isomorphic" to Microdata | `RdfaLite.rdfaSample`, `RdfaLite.microdataSample`, `RdfaLite.mapping_gives_sample`, `RdfaLite.same_triples`, `RdfaLite.sample_content` | simplified | the Microdata version is not printed and was reconstructed; extraction is a plain reading of the attributes, not the Microdata or RDFa processing rules |
| Background: mainEntity | mainEntity and mainEntityOfPage inverse; mainEntity related to about | `mainEntity_facts` | full | |
| Background: mainEntity | mainEntity only for the primary entity; about may have several | `Ex.mainEntityGuideline`, `Ex.mainEntity_page` | full | |
| Background: mainEntity | url and sameAs guidance (official pages, well-known pages) | none | informative | editorial advice with no checkable content |
| Background: identifier | GTIN codes and sku are sub-properties of identifier; isicV4 is not | `identifier_facts` | full | |
| Background: identifier | Prefer the syntaxes' built-in URI forms (itemid, resource, @id) | none | informative | advice about other syntaxes |
| Background: identifier | PropertyValue pair for typed identifiers; scheme short names in lowercase | `Ex.doi`, `Ex.isLowerName`, `Ex.identifier_propertyValue` | simplified | the pair read as propertyID = scheme, value = identifier (observation 3) |
| History | Previous related work | none | informative | informative |
| DataType | DataType subclass of rdfs:Class; direct data types Boolean, Date, DateTime, Number, Quantity, Text, Time | `dataType_metaclass`, `direct_dataTypes`, `Schema.dataTypes` | full | |
| Boolean | "Boolean: True or False", members True and False | `DT.isBooleanLex`, `boolean_members` | simplified | lexical forms not given; names, both IRI forms and true/false accepted (observation 4) |
| Text | "Data type: Text." | `DT.conforms` (`.text`) | full | any string |
| URL | "Data type: URL.", subclass of Text | `DT.DTParams.isURL` | parameter | URL syntax belongs to RFC 3986 / WHATWG URL |
| Number | "Data type: Number." with the digit and decimal-point guidelines | `DT.isNumberLex`, `DT.isDecimalBody` | simplified | sign allowed and no exponent: choices (observation 7) |
| Integer | Subclass of Number | `DT.isIntegerLex`, `DT.integer_is_number` | full | |
| Float | "Floating number", subclass of Number | `DT.isFloatLex`, `DT.float_is_number` | simplified | same lexical space as Number |
| Date | "A date value in ISO 8601 date format" | `DT.DTParams.isISODate`, `DT.isDateLex`, `DT.conforms` (`.date`) | parameter | the ISO 8601 date forms are the argument `DTParams.isISODate`; `DT.isDateLex` is the example instance |
| DateTime | "[-]CCYY-MM-DDThh:mm:ss[Z\|(+\|-)hh:mm]" | `DT.isDateTimeLex` | full | |
| Time | "hh:mm:ss[Z\|(+\|-)hh:mm]" | `DT.isTimeLex`, `DT.isHMS`, `DT.isTZ` | full | ranges 00-23/00-59 chosen (observation 5) |
| CssSelectorType, XPathType | Text representing a CSS selector / an XPath | `DT.DTParams.isCssSelector`, `DT.DTParams.isXPath` | parameter | the CSS and XPath grammars belong to other specifications |
| PronounceableText | "Data type: PronounceableText." | `DT.conforms` (`.pronounceableText`) | informative | a definition of the term with no lexical form: no requirement beyond being Text |
| Quantity, Distance, Energy, Mass | "of the form '<Number> <... unit of measure>'"; "'3 kg' or '4 milligrams'" | `DT.isNumberUnit`, `DT.DTParams.isUnit` | parameter | unit names are not listed anywhere |
| Duration | "use ISO 8601 duration format" | `DT.DTParams.isISODuration`, `DT.isDurationLex`, `DT.durationComponents` | parameter | the ISO 8601 duration forms are the argument `DTParams.isISODuration`; `DT.isDurationLex` is the example instance |
| Data types | Sub-class relation among data types; lexical spaces nest | `DT.DTKind.parent`, `DT.conforms_parent`, `datatype_hierarchy`, `two_roots` | full | |
| Data types | Literals in range checks | `litConforms` | full | typed literals must name a sub-type of the range and pass its check |
| Class | "A class, also often called a 'Type'; equivalent to rdfs:Class", subclass of Intangible | `Vocab.Class`, `Schema.ofGraph`, `class_property_equivalences` | full | |
| Property | "equivalent to rdf:Property" | `Vocab.Property`, `Schema.ofGraph`, `class_property_equivalences` | full | |
| domainIncludes | Property to class "(one of) the type(s) the property is expected to be used on" | `Schema.domainIncludes`, `reflection_meta` | full | |
| rangeIncludes | Property to class "(one of) the expected type(s) for values" | `Schema.rangeIncludes`, `reflection_meta` | full | |
| inverseOf | Inverse properties relate the same pairs in reversed direction | `Schema.inverseOf`, `inverseOf_symmetric` | simplified | inverse triples are not inferred in data graphs |
| supersededBy | Term to the term that supersedes it | `Schema.supersededBy`, `Finding.superseded`, `Ex.superseded_reported` | full | use of a superseded term is a warning |
| additionalType | Subproperty of rdf:type; URL values name classes, text values sparingly | `typesOf`, `Config.resolve`, `additionalType_is_type`, `Ex.additionalType_types` | simplified | free-text class labels type nothing unless resolvable |
| Thing, Intangible, Enumeration | Top type; enumerations under Intangible; members as named instances | `Schema.members`, `two_roots`, `Ex.enumeration_member_value` | full | |
| Role | Additional information about a relationship, attached to a Role entity | `Ex.teamRole`, `Ex.role_everywhere` | informative | a definition of the term; the pattern is checked in `Ex.teamRole`, `Ex.role_everywhere` |
| Developers | Editorial work in Turtle; download formats | none | informative | describes the editorial process and download formats; no requirement |
| Developers | http and https forms; consumers should accept both | `Ext.canonical`, `Ext.sameTerm`, `Ext.canonical_idem` | full | |
| Developers | JSON-LD context location and HTTP link header | none | informative | states where files are available; no requirement |
| Developers (OWL) | domainIncludes/rangeIncludes as rdfs:domain/rdfs:range with owl:unionOf; Text, URL, Role added to ranges; an approximation | `UnionDomainSat`, `UnionRangeSat`, `rdfs_implies_union`, `unionRange_mono`, `canonical`, `domainOk_iff_unionDomain`, `Ex.volcano_union_not_rdfs` | full | |
| Developers | D3 tree with one super-type per type | none | informative | describes an experimental download; no requirement |
| Extensions | Hosted extensions folded in, keep a label that may be dropped | `Ext.Sec`, `Ext.isCurrent`, `Ext.sectionOf`, `Ext.dropLabel_keeps_current` | full | |
| Extensions | Pending terms incorporated into the core or dropped | `Ext.Event`, `Ext.step`, `Ext.pending_decisions`, `Ext.attic_final` | full | |
| Extensions | Third-party external extensions continue, not approved by the steering group | `Ext.isExternal` | informative | states that the steering group does not approve external extensions; `Ext.isExternal` is the namespace test |
| Extensions | Earlier extension mechanisms (2011-2014, 2014-2018) | none | informative | the sentence is only a link to the superseded documents, which are not in the saved text |
| Schemas | Sections; pending cautioned, meta not for the public Web, attic not to be used | `Ext.Advice`, `Ext.advice`, `Ext.meta_section`, `Ext.pending_datatypes` | full | |
| Schemas | Pending and attic updated without a full release | `Ext.updatableWithoutRelease` | full | |
| Schemas | Counts: 826 types, 1,540 properties, 19 data types, 96 enumerations, 544 members | none | informative | a statement of fact about the current release, no requirement (observation 1 notes that it disagrees with the data type count of the vocabulary file) |

## Validation

- Data model, multiple values: the JSON-LD Recipe `@list` example decodes to its three steps in
  order (`Ex.recipe_list_decodes`); with collection support it has no finding
  (`Ex.recipe_ok_with_collections`), without it the list node is reported
  (`Ex.recipe_without_collections`). The HowToStep sentence is checked with an rdf:Seq and an
  rdf:Bag (`Ex.howto_steps_ok`, `Ex.howto_person`, `Ex.howto_blank_person`).
- Conformance cases: text for a Person (`Ex.text_for_person`), URL and Role everywhere
  (`Ex.url_everywhere`, `Ex.role_everywhere`), a non-number for an Integer is not rescued
  (`Ex.integer_not_relaxed`), Book and Product at once (`Ex.book_and_product`), an untyped
  description gets only a warning (`Ex.untyped_warning`), the Volcano and Country cases
  (`Ex.volcano_fax_country_hours`).
- RDFS against OWL readings: `Ex.rdfs_reading_fax` (RDFS makes anything with a fax number a
  Person, a ContactPoint and an Organization), `Ex.volcano_union_not_rdfs`.
- RDFa Lite: the four rules turn the reconstructed Microdata version into the printed sample
  (`RdfaLite.mapping_gives_sample`); both give the same 19 triples
  (`RdfaLite.same_triples`, `RdfaLite.sample_content`).
- Vocabulary fragment against the term pages: `direct_dataTypes` (the 7 data types listed on
  the DataType page), `datatype_hierarchy` (breadcrumbs), `two_roots`, `boolean_members`,
  `class_property_equivalences`, `reflection_meta`, `inverseOf_symmetric`, `mainEntity_facts`,
  `identifier_facts`, `additionalType_is_type`, `frag_roundtrip`; meta-section page:
  `Ext.meta_section` (exactly the 6 terms listed), `Ext.pending_datatypes`.
- Data types: 33 examples in `DataTypes.lean` taken from the term definitions (the Number
  guidelines, the DateTime and Time patterns, the examples '7 ft', '7 kg', '3 kg',
  '4 milligrams', and ISO 8601 durations).
- There is no official test suite for the data model.

## Stated claims not proved

- "While the computational properties of systems with a single domain and range are easier to
  understand" (data model): not formalised.
- "All of Schema.org can be used with the RDFa Lite syntax" and "Our use of Microdata maps easily
  into RDFa Lite": checked only on the Product sample.
- Modelling claims, not from the documents: that the closure fuel (number of edges + 1) is
  enough (only soundness is proved), and that the whole check, not only `Graph.values`, ignores
  triple order (checked on one example, `Ex.order_irrelevant_example`).

## Observations

1. Schemas page, "Organization of Schemas": "The vocabulary currently consists of 826 Types,
   1540 Properties 19 Datatypes, 96 Enumerations and 544 Enumeration members." In the saved
   vocabulary file of the same release, 17 classes are `schema:DataType` or below it (7 direct,
   10 sub-classes), counted by script. Choice: counts are not checked in Lean. Narrow.
2. Mapping to RDFa Lite: "itemtype is replaced with typeof." The printed sample writes
   `typeof="Product"`, a name relative to the added `vocab`, while a Microdata `itemtype` is an
   absolute URL. Choice: the replacement also makes the value relative (`RdfaLite.shorten`); a
   literal replacement would give the same triples. Narrow (ambiguity).
3. Background notes, identifier: "a PropertyValue pair ('name', 'identifier') pair can be used".
   PropertyValue's own properties are `propertyID` and `value`; the text does not say which
   properties carry the pair. Choice: propertyID = scheme name, value = identifier. Narrow
   (ambiguity).
4. Boolean: "Boolean: True or False." No lexical form is given, and Boolean has enumerated
   members (True, False) without being an Enumeration. Choice: member names, their http and https
   IRIs, and `true`/`false`. Narrow.
5. Time: "in the form hh:mm:ss[Z|(+|-)hh:mm] (see XML schema for details)". The pattern has no
   fractional seconds, while XML Schema `time` allows them and also 24:00:00. Choice: the
   pattern, with ranges 00-23, 00-59, 00-59. Narrow (ambiguity).
6. Date: "A date value in ISO 8601 date format." ISO 8601 has many date forms. Choice: only
   CCYY-MM-DD. Narrow (ambiguity).
7. Number: the usage guidelines fix the digits and the decimal point, but not signs or exponents.
   Choice: an optional sign, no exponent. Narrow (ambiguity).
8. Conformance: "some types such as Role and URL can be used with all properties". It is not
   said whether an IRI reference counts as a URL value, or how a Role node, which carries the
   property it qualifies, meets that property's domain. Choice: both accepted in lenient mode
   only. Narrow (ambiguity).
9. Collections: "the declared range of the property applies to the individual elements within
   the collection" alongside "rdf:Alt: A group of alternative values (where typically only one
   is chosen)". Choice: every element of an Alt is checked. Narrow (ambiguity).
10. Developers page, OWL: "Included in the range values are the, implicit within the vocabulary,
    default values of Text, URL, and Role." The data model's Conformance section relaxes the
    range only towards text where a sub-class of Thing is expected (plus Role and URL
    everywhere). For a property with range Integer (for example ratingCount), the OWL reading
    accepts any Text, while the data model's reading does not (`Ex.integer_not_relaxed`). The
    developers page itself calls the OWL file "an approximation". Choice: the data model's
    reading for the checker, with the OWL reading as `UnionRangeSat`. Narrow.
11. Term pages: the URL page is headed "A Schema.org Type" while the Text page (its
    super-class) is headed "A Schema.org Data Type", although URL is below DataType through Text.
    Choice: URL treated as a data type (`two_roots`, `datatype_hierarchy`). Narrow.
