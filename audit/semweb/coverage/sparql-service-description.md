# SPARQL 1.1 Service Description: Lean translation coverage

## Documents

- SPARQL 1.1 Service Description, W3C Recommendation, 21 March 2013 (editor G. T. Williams), `https://www.w3.org/TR/sparql11-service-description/`; saved as `<scratch>/full/sparql-service-description/src/sd.html` (text extract `sd.txt`).
- Published vocabulary file `http://www.w3.org/ns/sparql-service-description`, fetched by content negotiation as Turtle (`src/sd.ttl`) and RDF/XML (`src/sd.rdf`); the Turtle form is the one transcribed.
- W3C errata page `https://www.w3.org/2013/sparql-errata` (`src/errata.html`): one entry for this document, errata-sd-1, "Wrong/missing link in section 1.1" (editorial, no formal content).
- Companion registries the document refers to in 3.4.9 (only their IRI lists are used): Unique URIs for Entailment Regimes (`src/ent.ttl`), for OWL 2 Profiles (`src/prof.ttl`), for File Formats (`src/formats.html`). The task named a "Graph Store / entailment profile IRIs" Note; the document refers to the three registries above, and nothing about the Graph Store HTTP Protocol, so those three are what was translated.
- No earlier fragment module or audit report exists for this specification.

## Summary

- 72 items in the inventory: 55 full, 10 simplified, 4 parameter, 3 omitted.
- Lean: 1,202 lines in `Owl2Verify/SemWeb/Full/SparqlServiceDescription.lean` (umbrella) and `Owl2Verify/SemWeb/Full/SparqlServiceDescription/{Core,Usage,Example1,Example2,Example3,Extras}.lean`; 86 theorems and 1 example, all proved with `decide` (some `decide +kernel`), `rfl` or short proofs; no `sorry`, `axiom`, `native_decide`; the main theorems depend on at most `propext`, `Classical.choice`, `Quot.sound`.
- Limits, in plain words: (1) HTTP, RDF parsing, RDFa, media types and content negotiation are parameters of an `Env` structure, not modelled; the example service is checked only against a toy parser. (2) The meaning of domain, range, subclass and sub-property is a local copy of six RDFS rules, not the RDF Semantics model theory, and the executable closure is proved sound but not complete. (3) Most of Section 3 is prose-only constraints (MUST on `sd:name`, default graph, linking); they are translated as checks over graphs with my reading of the vague wording, and the registries are transcribed as IRI lists only.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1 | "SPARQL Service" (a SPARQL Protocol service) | `SparqlService` | parameter | Protocol conformance delegated; a service is endpoint plus HTTP behaviour `serve` |
| 1.1 | "SPARQL endpoint" (URI where the service listens) | `SparqlService.endpoint` | parameter | a String; IRI syntax delegated |
| 2 | SHOULD return a description at the endpoint on GET without query string | `IsDescriptionRequest`, `ReturnsDescription` | full | status modelled as 2xx (document names none) |
| 2 | MUST be made available in an RDF serialization | `ReturnsDescription` (media type test), `Env.isRdfMediaType` | parameter | which media types are RDF is a parameter |
| 2 | MAY be embedded in (X)HTML by RDFa | `Env.isRdfaHostMediaType`, `Env.parse` | parameter | RDFa extraction delegated to the parser parameter |
| 2 | SHOULD use content negotiation for other RDF representations | `NegotiatesContent` | simplified | exact-Accept only; q-values and wildcards delegated |
| 3.1 | Namespace IRI `http://www.w3.org/ns/sparql-service-description#`, prefix `sd` | `sdNamespace`, `Iri.full`, `sd_full` | full |  |
| 3.1 | Ontology RDF encoding available by content negotiation from the namespace IRI | - | omitted | HTTP behaviour of w3.org; the file itself is transcribed |
| 3.2.1 | `sd:endpoint`: domain, range, super-property, type, meaning | `docEntries` entry `endpoint`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_endpoint` |
| 3.2.2 | `sd:feature`: domain, range, super-property, type, meaning | `docEntries` entry `feature`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_feature` |
| 3.2.3 | `sd:defaultEntailmentRegime`: domain, range, super-property, type, meaning | `docEntries` entry `defaultEntailmentRegime`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_defaultEntailmentRegime` |
| 3.2.4 | `sd:entailmentRegime`: domain, range, super-property, type, meaning | `docEntries` entry `entailmentRegime`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_entailmentRegime` |
| 3.2.5 | `sd:defaultSupportedEntailmentProfile`: domain, range, super-property, type, meaning | `docEntries` entry `defaultSupportedEntailmentProfile`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_defaultSupportedEntailmentProfile` |
| 3.2.6 | `sd:supportedEntailmentProfile`: domain, range, super-property, type, meaning | `docEntries` entry `supportedEntailmentProfile`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_supportedEntailmentProfile` |
| 3.2.7 | `sd:extensionFunction`: domain, range, super-property, type, meaning | `docEntries` entry `extensionFunction`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_extensionFunction` |
| 3.2.8 | `sd:extensionAggregate`: domain, range, super-property, type, meaning | `docEntries` entry `extensionAggregate`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_extensionAggregate` |
| 3.2.9 | `sd:languageExtension`: domain, range, super-property, type, meaning | `docEntries` entry `languageExtension`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_languageExtension` |
| 3.2.10 | `sd:supportedLanguage`: domain, range, super-property, type, meaning | `docEntries` entry `supportedLanguage`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_supportedLanguage` |
| 3.2.11 | `sd:propertyFeature`: domain, range, super-property, type, meaning | `docEntries` entry `propertyFeature`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_propertyFeature` |
| 3.2.12 | `sd:defaultDataset`: domain, range, super-property, type, meaning | `docEntries` entry `defaultDataset`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_defaultDataset` |
| 3.2.13 | `sd:availableGraphs`: domain, range, super-property, type, meaning | `docEntries` entry `availableGraphs`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_availableGraphs` |
| 3.2.14 | `sd:resultFormat`: domain, range, super-property, type, meaning | `docEntries` entry `resultFormat`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_resultFormat` |
| 3.2.15 | `sd:inputFormat`: domain, range, super-property, type, meaning | `docEntries` entry `inputFormat`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_inputFormat` |
| 3.2.16 | `sd:defaultGraph`: domain, range, super-property, type, meaning | `docEntries` entry `defaultGraph`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_defaultGraph` |
| 3.2.17 | `sd:namedGraph`: domain, range, super-property, type, meaning | `docEntries` entry `namedGraph`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_namedGraph` |
| 3.2.18 | `sd:name`: domain, range, super-property, type, meaning | `docEntries` entry `name`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_name` |
| 3.2.19 | `sd:graph`: domain, range, super-property, type, meaning | `docEntries` entry `graph`; `fileEntries`; `struct_agreement` | full | meaning kept as the document text; compared in `comment_graph` |
| 3.3.1 | class `sd:Service` | `docEntries` entry `Service`; `fileEntries`; `comment_Service` | full |  |
| 3.3.2 | class `sd:Feature` | `docEntries` entry `Feature`; `fileEntries`; `comment_Feature` | full |  |
| 3.3.3 | class `sd:Language` | `docEntries` entry `Language`; `fileEntries`; `comment_Language` | full |  |
| 3.3.4 | class `sd:Function` | `docEntries` entry `Function`; `fileEntries`; `comment_Function` | full |  |
| 3.3.5 | class `sd:Aggregate` | `docEntries` entry `Aggregate`; `fileEntries`; `comment_Aggregate` | full |  |
| 3.3.6 | class `sd:EntailmentRegime` | `docEntries` entry `EntailmentRegime`; `fileEntries`; `comment_EntailmentRegime` | full |  |
| 3.3.7 | class `sd:EntailmentProfile` | `docEntries` entry `EntailmentProfile`; `fileEntries`; `comment_EntailmentProfile` | full |  |
| 3.3.8 | class `sd:GraphCollection` | `docEntries` entry `GraphCollection`; `fileEntries`; `comment_GraphCollection` | full |  |
| 3.3.9 | class `sd:Dataset` | `docEntries` entry `Dataset`; `fileEntries`; `comment_Dataset` | full |  |
| 3.3.10 | class `sd:Graph` | `docEntries` entry `Graph`; `fileEntries`; `comment_Graph` | full |  |
| 3.3.11 | class `sd:NamedGraph` | `docEntries` entry `NamedGraph`; `fileEntries`; `comment_NamedGraph` | full |  |
| 3.4.1 | instance `sd:SPARQL10Query` | `docEntries` entry `SPARQL10Query`; `comment_SPARQL10Query` | full |  |
| 3.4.2 | instance `sd:SPARQL11Query` | `docEntries` entry `SPARQL11Query`; `comment_SPARQL11Query` | full |  |
| 3.4.3 | instance `sd:SPARQL11Update` | `docEntries` entry `SPARQL11Update`; `comment_SPARQL11Update` | full |  |
| 3.4.4 | instance `sd:DereferencesURIs` | `docEntries` entry `DereferencesURIs`; `comment_DereferencesURIs` | full |  |
| 3.4.5 | instance `sd:UnionDefaultGraph` | `docEntries` entry `UnionDefaultGraph`; `comment_UnionDefaultGraph` | full |  |
| 3.4.6 | instance `sd:RequiresDataset` | `docEntries` entry `RequiresDataset`; `comment_RequiresDataset` | full |  |
| 3.4.7 | instance `sd:EmptyGraphs` | `docEntries` entry `EmptyGraphs`; `comment_EmptyGraphs` | full |  |
| 3.4.8 | instance `sd:BasicFederatedQuery` | `docEntries` entry `BasicFederatedQuery`; `comment_BasicFederatedQuery` | full |  |
| 3.4.8/3.4.7 | "MUST NOT remove graphs that are left empty" (sd:EmptyGraphs), behaviour of a graph store | - | omitted | behaviour of a graph store (SPARQL Update 3.1); the term itself is transcribed |
| 3.4.9 | Entailment regime IRIs (members of sd:EntailmentRegime) | `entailmentRegimeNames`, `registryTriples`, `section349Claims` | simplified | only the IRI list of the registry page; living page |
| 3.4.9 | OWL 2 profile IRIs (members of sd:EntailmentProfile) | `owl2ProfileNames` | simplified | as above |
| 3.4.9 | File format IRIs (members of formats:Format) | `formatNames` | simplified | list as of the registry page (2014/2015); only RDF_XML and Turtle are used by the document |
| published file | all 41 terms transcribed axiom by axiom (type, subPropertyOf, subClassOf, domain, range, label, comment) | `fileEntries` | full | Turtle form saved as `src/sd.ttl`; RDF/XML form `src/sd.rdf` read for consistency only (not separately transcribed) |
| published file | file vs document: structural axioms agree on all 38 shared terms | `struct_agreement`, `doc_triples_in_file` | full | decidable |
| published file | file-only: `rdf:Property` typing, `sd:supportedVersion`, `sd:SPARQLQuery`, `sd:SPARQLUpdate` | `property_typing_only_in_file`, `file_only_terms` | full | decidable |
| published file | file vs document: comment text (14 differ, 24 equal; 5 terms have extra document paragraphs) | `comment_<term>` x 38, `commentDifferent`, `commentSame`, `extra_paragraph_terms` | full |  |
| published file | counts: 5 Feature instances, 3 vs 5 Language instances | `instance_counts` | full |  |
| 3.x | RDFS reading of domain/range/subClassOf/subPropertyOf | `ruleOut`, `Derives`, `InstanceOf`, `closure`, `closure_sound` | simplified | local copy of rdfs2,3,5,7,9,11; model theory delegated; completeness of `closure` not proved |
| 3.2.1 | "The object of the sd:endpoint property is an IRI." | `endpointObjectsAreIris` | full |  |
| 3.2.18 | "The object of the sd:name property is an IRI." | `nameObjectsAreIris` | full |  |
| 3.2.1, 3.2.12 | owl:InverseFunctionalProperty on sd:endpoint and sd:defaultDataset | `inverseFunctional`, `inverse_functional_properties` | simplified | syntactic distinctness; OWL would entail owl:sameAs |
| 3.2.17 | named graph description "MUST include the sd:name property and MAY include the sd:graph property" | `namedGraphsHaveName` | full | MAY needs no check |
| 3.3.8 | "Each named graph description belonging to an sd:GraphCollection MUST be linked with the sd:namedGraph predicate" | `namedGraphsLinked` | simplified | reading of "belonging to" is mine (see Observations) |
| 3.3.9 | "The default graph of an sd:Dataset MUST be linked with the sd:defaultGraph predicate" | `datasetsHaveDefaultGraph`, `defaultGraphLinked` | simplified | two readings, both checked |
| 3.2.5 | no conformance requirement relating entailment profile to regime | `no_regime_profile_coupling` | full | absence of axioms |
| 3.3.10 | sd:Graph: no properties with domain sd:Graph defined here | `class_hierarchy`, `docEntries` | full |  |
| 4.1 | RDF/XML service description (example) | `exampleRdfXml` | full | hand-parsed; RDF/XML parsing delegated |
| 4.2 | Turtle service description (example) | `exampleTurtle` | full | hand-parsed |
| 4 | HTTP traces of the example (requests and headers) | `exampleService` | simplified | only status, media type and body token modelled |
| 4 | prose of the example (services, formats, function, one named graph, 100 and 2000 triples) | `example_prose`, `example_owl2rl_is_regime_plus_profile` | full |  |
| 5 | bullet 1: MUST return RDF content when the endpoint URL is accessed as in section 2 | `Conformant` (status and parse) | full |  |
| 5 | bullet 2: content MUST include a triple `?service sd:endpoint <service-endpoint-URL>` | `HasEndpointTriple` | full |  |
| 5 | bullet 3: MUST use the vocabulary in accordance with section 3 | `usageOK` | simplified | usage conditions listed above |
| A | references, change log | - | omitted | no normative content |

## Validation

- Document versus published file, term by term: `struct_agreement` (all 38 shared terms agree on type, subPropertyOf, subClassOf, domain, range), `doc_triples_in_file`, `property_typing_only_in_file`, `file_only_terms`, `doc_only_terms`, `comment_<term>` (38 theorems: 24 equal, 14 different), `comment_lists_partition`, `extra_paragraph_terms`, `entry_counts`, `doc_property_count`, `doc_class_count`, `doc_instance_count`, `file_counts`, `instance_counts`, `no_range_properties`, `one_domain_each`, `feature_subproperties`, `inverse_functional_properties`, `class_hierarchy`, `no_disjointness`, `file_axiom_kinds`.
- Example of Section 4: `example_serialisations_agree` (RDF/XML and Turtle are the same graph), `example_prose`, `example_owl2rl_is_regime_plus_profile`, `example_usage_ok_doc` and `example_usage_ok_file` (usage conditions hold with either reading of the vocabulary), `example_typings` and `example_non_typings` (RDFS derivations such as `ent:RDFS` an `sd:EntailmentRegime`, `RDF_XML` a Format), `usage_violations_detected` (four deliberately broken variants are rejected).
- Section 2 and 5: `exampleService_conformant`, `exampleService_returns`, `exampleService_negotiates`, `nonRdfService_not_conformant`, `no_endpoint_triple_fails`, `conformant_returns_description` (MUST of section 5 implies the SHOULD of section 2).
- Rule set: `language_is_feature`, `dataset_namedGraph_wellTyped` (derivations in the inductive `Derives`), `closure_sound`, `instOf_sound`.
- There is no official test suite for this specification.

## Stated claims not proved

- The document states no theorem. Not proved: completeness of the executable `closure` with respect to `Derives`; that the toy parser matches real RDF/XML and Turtle parsing; that the registry lists are complete (living pages).
- "An entailment profile MAY impose restrictions on what constitutes valid RDF with respect to entailment" (3.3.7) is not formalised (no model theory for profiles).

## Observations

1. 3.4.3, verbatim: "sd:SPARQLUpdate is an sd:Language representing the SPARQL 1.1 Update language [UPDATE11]." under the heading `sd:SPARQL11Update`. The published file repeats it as the comment of `sd:SPARQL11Update`. Choice: the term is `sd:SPARQL11Update`, text kept verbatim. New (editorial).
2. 3.3.3, verbatim: "This document defines three instances of sd:Language: sd:SPARQL10Query, sd:SPARQL11Query, and sd:SPARQL11Update." The published file says "five instances ... sd:SPARQLQuery, sd:SPARQLUpdate, sd:SPARQL10Query, sd:SPARQL11Query, and sd:SPARQL11Update" and declares them; the document has no section for `sd:SPARQLQuery` and `sd:SPARQLUpdate`. Choice: both readings kept (`instance_counts`). New.
3. The file declares `sd:supportedVersion` (domain `sd:Service`, range `rdfs:Resource`, sub-property of `sd:feature`), which the document never mentions (19 properties in the document, 20 in the file). Choice: the document reading omits it; recorded in `file_only_terms`. New.
4. Section 2, verbatim: "SPARQL services made available via the SPARQL Protocol SHOULD return a service description document" versus Section 5: "A SPARQL service conformant with this specification: MUST return RDF content when the service endpoint URL is accessed as described in section 2". A SHOULD becomes a MUST by reference. Choice: `ReturnsDescription` (SHOULD) and `Conformant` (MUST) kept separate, and the MUST implies the SHOULD. New.
5. Neither section names an HTTP status for the successful response. Choice: any 2xx (`statusOk`). New.
6. 3.4.9, verbatim: "Unique URIs for Semantic Web Entailment Regimes [ENTAILMENT] (members of the class sd:EntailmentRegime ...)". The registry page states `ent:Entailment a rdfs:Class` and lists the regimes with `rdfs:seeAlso`; no page asserts membership in `sd:EntailmentRegime` or `sd:EntailmentProfile` (the profile page uses `prof:Profile`). Membership follows only from the range axioms when an IRI is used as an object (`registries_do_not_assert_sd_membership`, `example_typings`). New.
7. Section 4 prose, verbatim: "the graph named http://www.example/named-graph contains 2000 triples and supports OWL2 RL entailment". The graph states `sd:entailmentRegime ent:OWL-RDF-Based` and `sd:supportedEntailmentProfile prof:RL`; there is no regime called OWL 2 RL, and 3.2.5 says no compatibility requirement is made. Choice: example kept as written. New.
8. 3.2.17, 3.3.8, 3.3.9 are MUST sentences that the published file does not encode: it has only type, subPropertyOf, subClassOf, domain and range axioms (`file_axiom_kinds`), no cardinality restriction. So a description violating them is still consistent RDFS (`no_disjointness`). Choice: encoded as separate checks (`usageOK`). New.
9. 3.3.8, verbatim: "Each named graph description belonging to an sd:GraphCollection MUST be linked with the sd:namedGraph predicate." "Belonging to" is not defined. Choice: a non-`rdf:type` triple from a derivable GraphCollection to a derivable NamedGraph must use `sd:namedGraph`. Similarly for 3.3.9. New.
10. 3.2.1 and 3.2.12 declare `owl:InverseFunctionalProperty` (endpoint, defaultDataset). Under OWL semantics two services with the same endpoint become `owl:sameAs`, not an error; the document treats it as a constraint on descriptions. Choice: syntactic check (`inverseFunctional`). New.
11. `sd:entailmentRegime` and `sd:supportedEntailmentProfile` (on named graphs) are not sub-properties of `sd:feature`, while their `default...` counterparts on the service are. Choice: as written (`feature_subproperties`). New, probably intended.
12. Wording differences between document and file comments, all compared by `comment_<term>`: the document adds citations and links (for example "[SPROT]", "[QUERY10]"), the file lacks a full stop in `sd:extensionAggregate`, `sd:availableGraphs` has "either via" in the file only, `sd:endpoint` reads "Relates an instance of sd:Service to a SPARQL endpoint ..." in the document and "The SPARQL endpoint of an sd:Service ..." in the file, and the file `sd:inputFormat` lacks "(see also sd:DereferencesURIs below)". Editorial. New.
13. 3.1: "An RDF encoding of the Service Description ontology is available by HTTP content negotiation from the namespace IRI." True on the day of fetching (Turtle and RDF/XML both returned); not modelled.
