# Full Lean translations of the Semantic Web specifications

The modules under `Owl2Verify/SemWeb/Full/` translate each specification as a whole: every
normative definition, condition, rule, grammar production and algorithm as a Lean declaration
with the section number in its doc comment. This differs from the earlier `Owl2Verify/SemWeb/*.lean`
modules, which model only what each audit finding needs.

Each specification has a coverage file here. Its table has one row per normative item, with a
status:

- **full**: translated as the text states it;
- **simplified**: translated with a stated simplification;
- **parameter**: what the document delegates elsewhere (Unicode tables, regular expressions, IRI
  resolution, hash functions, floating point, another specification) is an explicit argument or
  structure field, never an axiom;
- **omitted**: normative, not translated, with the reason;
- **informative**: a row for text that states no requirement (introductions, notes, examples
  translated elsewhere, security considerations and
  permissions (MAY) without a SHOULD or MUST); not counted among the normative items.

| Specification | Module | Full | Simplified | Parameter | Omitted | Lean lines | Coverage |
|---|---|---|---|---|---|---|---|
| RDF 1.1 Concepts and Abstract Syntax | `RdfConcepts` | 47 | 0 | 7 | 0 | 3,124 | [rdf-concepts.md](rdf-concepts.md) |
| RDF 1.1 Semantics | `RdfSemanticsFull` | 150 | 7 | 11 | 2 | 6,703 | [rdf-semantics.md](rdf-semantics.md) |
| RDF 1.2 Concepts and Semantics (new parts, drafts) | `Rdf12` | 97 | 5 | 10 | 3 | 4,675 | [rdf12.md](rdf12.md) |
| N-Triples, N-Quads, Turtle, TriG | `TurtleFamily` | 64 | 0 | 2 | 0 | 4,824 | [turtle-family.md](turtle-family.md) |
| RDF Dataset Canonicalization (RDFC-1.0) | `Rdfc10` | 109 | 5 | 3 | 1 | 2,829 | [rdfc10.md](rdfc10.md) |
| Direct Mapping of Relational Data to RDF | `DirectMapping` | 81 | 12 | 3 | 0 | 2,058 | [direct-mapping.md](direct-mapping.md) |
| R2RML | `R2rml` | 113 | 1 | 17 | 0 | 3,466 | [r2rml.md](r2rml.md) |
| RDFa Core 1.1 | `Rdfa` | 133 | 0 | 14 | 0 | 5,850 | [rdfa.md](rdfa.md) |
| JSON-LD 1.1 grammar, context processing, expansion | `JsonLdExpand` | 469 | 4 | 3 | 0 | 9,217 | [jsonld-expand.md](jsonld-expand.md) |
| JSON-LD 1.1 compaction, flattening, RDF conversion | `JsonLdRdf` | 207 | 0 | 6 | 0 | 5,355 | [jsonld-rdf.md](jsonld-rdf.md) |
| OWL 2 Structural Specification | `OwlStructuralFull` | 134 | 0 | 4 | 1 | 6,593 | [owl-structural.md](owl-structural.md) |
| OWL 2 datatype maps, rdf:PlainLiteral | `OwlDatatypes` | 71 | 2 | 7 | 0 | 3,423 | [owl-datatypes.md](owl-datatypes.md) |
| OWL 2 Direct Semantics | `OwlDirectSemantics` | 122 | 3 | 5 | 0 | 2,880 | [owl-direct-semantics.md](owl-direct-semantics.md) |
| OWL 2 Mapping to RDF Graphs | `OwlMappingRdf` | 287 | 0 | 2 | 2 | 3,601 | [owl-mapping-rdf.md](owl-mapping-rdf.md) |
| OWL 2 RDF-Based Semantics | `OwlRdfBasedFull` | 260 | 7 | 6 | 1 | 3,496 | [owl-rdf-based.md](owl-rdf-based.md) |
| OWL 2 Profiles | `OwlProfilesFull` | 80 | 1 | 7 | 4 | 3,510 | [owl-profiles.md](owl-profiles.md) |
| SPARQL 1.1 Query, section 18 (algebra) | `SparqlAlgebra` | 150 | 1 | 9 | 1 | 4,081 | [sparql-algebra.md](sparql-algebra.md) |
| SPARQL 1.1 Query, sections 15-17, 19 | `SparqlExpressions` | 169 | 1 | 22 | 0 | 6,405 | [sparql-expressions.md](sparql-expressions.md) |
| SPARQL 1.1 Update | `SparqlUpdate` | 95 | 3 | 8 | 1 | 3,896 | [sparql-update.md](sparql-update.md) |
| SPARQL 1.1 Entailment Regimes | `SparqlEntailmentFull` | 119 | 8 | 18 | 2 | 5,406 | [sparql-entailment.md](sparql-entailment.md) |
| SHACL (Core and SHACL-SPARQL) | `ShaclFull` | 130 | 4 | 17 | 0 | 4,433 | [shacl.md](shacl.md) |
| ShEx 2.1 | `Shex` | 261 | 2 | 13 | 1 | 7,987 | [shex.md](shex.md) |
| RIF-BLD and RIF-Core | `RifBldCore` | 100 | 3 | 7 | 0 | 4,454 | [rif-bld-core.md](rif-bld-core.md) |
| RIF-PRD | `RifPrd` | 106 | 0 | 10 | 0 | 6,120 | [rif-prd.md](rif-prd.md) |
| RIF-FLD, RIF RDF and OWL Compatibility | `RifFldSwc` | 109 | 9 | 8 | 0 | 6,099 | [rif-fld-swc.md](rif-fld-swc.md) |
| RIF Datatypes and Built-Ins | `RifDtb` | 318 | 0 | 10 | 0 | 4,441 | [rif-dtb.md](rif-dtb.md) |
| SWRL | `Swrl` | 166 | 10 | 13 | 3 | 4,657 | [swrl.md](swrl.md) |
| SKOS Reference (with SKOS-XL) | `Skos` | 84 | 1 | 4 | 0 | 3,442 | [skos.md](skos.md) |
| PROV-DM, PROV-CONSTRAINTS, PROV-O | `Prov` | 206 | 2 | 5 | 1 | 5,773 | [prov.md](prov.md) |
| OWL-Time | `OwlTime` | 125 | 0 | 7 | 0 | 3,784 | [owl-time.md](owl-time.md) |
| SOSA/SSN | `SosaSsn` | 50 | 0 | 2 | 0 | 5,412 | [sosa-ssn.md](sosa-ssn.md) |
| ORG and DCAT 3 | `OrgDcat` | 134 | 9 | 3 | 1 | 5,106 | [org-dcat.md](org-dcat.md) |
| RDF 1.1 XML Syntax | `RdfXml` | 88 | 0 | 6 | 0 | 3,968 | [rdf-xml.md](rdf-xml.md) |
| RDF Schema 1.1 | `RdfSchema` | 93 | 3 | 3 | 0 | 2,534 | [rdf-schema.md](rdf-schema.md) |
| XML Schema 1.1 Part 2: Datatypes | `XsdDatatypes` | 94 | 2 | 7 | 2 | 5,660 | [xsd-datatypes.md](xsd-datatypes.md) |
| JSON-LD 1.1 Framing | `JsonLdFraming` | 158 | 8 | 13 | 1 | 3,587 | [jsonld-framing.md](jsonld-framing.md) |
| OWL 2 Manchester Syntax | `OwlManchester` | 75 | 0 | 4 | 0 | 4,910 | [owl-manchester.md](owl-manchester.md) |
| OWL 2 XML Serialization | `OwlXml` | 39 | 4 | 7 | 0 | 4,421 | [owl-xml.md](owl-xml.md) |
| OWL 2 Conformance | `OwlConformance` | 59 | 3 | 12 | 0 | 2,847 | [owl-conformance.md](owl-conformance.md) |
| SPARQL 1.1 Query, sections 1-14 and grammar | `SparqlQueryForms` | 95 | 5 | 9 | 0 | 7,771 | [sparql-query-forms.md](sparql-query-forms.md) |
| SPARQL 1.1 Federated Query | `SparqlFederated` | 61 | 3 | 6 | 2 | 2,258 | [sparql-federated.md](sparql-federated.md) |
| SPARQL 1.1 result formats (XML, JSON, CSV/TSV) | `SparqlResults` | 65 | 1 | 4 | 0 | 4,126 | [sparql-results.md](sparql-results.md) |
| SPARQL 1.1 Protocol and Graph Store HTTP Protocol | `SparqlProtocol` | 62 | 5 | 8 | 1 | 4,236 | [sparql-protocol.md](sparql-protocol.md) |
| SPARQL 1.1 Service Description | `SparqlServiceDescription` | 71 | 2 | 6 | 0 | 2,167 | [sparql-service-description.md](sparql-service-description.md) |
| Linked Data Platform 1.0 | `Ldp` | 117 | 7 | 9 | 1 | 5,565 | [ldp.md](ldp.md) |
| RDF Data Cube Vocabulary | `DataCube` | 79 | 3 | 4 | 1 | 3,483 | [data-cube.md](data-cube.md) |
| CSV on the Web (model, metadata, csv2rdf, csv2json) | `Csvw` | 90 | 2 | 7 | 1 | 6,698 | [csvw.md](csvw.md) |
| Web Annotation Data Model and Vocabulary | `WebAnnotation` | 104 | 10 | 8 | 3 | 4,117 | [web-annotation.md](web-annotation.md) |
| ODRL Information Model and Vocabulary 2.2 | `Odrl` | 97 | 6 | 9 | 5 | 4,851 | [odrl.md](odrl.md) |
| Verifiable Credentials Data Model 2.0 | `VerifiableCredentials` | 71 | 6 | 13 | 0 | 5,239 | [verifiable-credentials.md](verifiable-credentials.md) |
| ActivityPub | `ActivityPub` | 146 | 10 | 13 | 0 | 4,343 | [activity-pub.md](activity-pub.md) |
| Activity Streams 2.0 and Activity Vocabulary | `ActivityStreams` | 73 | 20 | 11 | 6 | 4,535 | [activity-streams.md](activity-streams.md) |
| DCMI Metadata Terms, DCMI Abstract Model and FOAF 0.99 | `DcTerms` | 28 | 6 | 2 | 1 | 7,109 | [dc-terms.md](dc-terms.md) |
| Decentralized Identifiers (DIDs) v1.0 | `DidCore` | 121 | 18 | 13 | 6 | 4,478 | [did-core.md](did-core.md) |
| OGC GeoSPARQL 1.1 | `GeoSparql` | 70 | 5 | 30 | 0 | 3,305 | [geosparql.md](geosparql.md) |
| Gleaning Resource Descriptions from Dialects of Languages (GRDDL) | `Grddl` | 57 | 16 | 7 | 1 | 2,435 | [grddl.md](grddl.md) |
| HTML+RDFa 1.1 - Second Edition (with RDFa Lite 1.1, XHTML+RDFa 1.1, Microdata to RDF) | `HtmlRdfa` | 97 | 6 | 19 | 9 | 3,127 | [html-rdfa.md](html-rdfa.md) |
| URI, IRI and language tag foundations (RFC 3986, RFC 3987, BCP 47 = RFC 5646 + RFC 4647) | `IriLang` | 90 | 8 | 14 | 6 | 3,667 | [iri-lang.md](iri-lang.md) |
| YAML-LD 1.0, Streaming JSON-LD, CBOR-LD 1.0 | `JsonLdExtras` | 110 | 14 | 14 | 2 | 4,777 | [jsonld-extras.md](jsonld-extras.md) |
| Linked Data Notifications (with WebSub) | `Ldn` | 110 | 10 | 20 | 4 | 3,387 | [ldn.md](ldn.md) |
| Notation3 Language, Notation3 Semantics and N3 Builtins | `N3` | 72 | 11 | 8 | 1 | 4,132 | [n3.md](n3.md) |
| OBO Flat File Format 1.4 Syntax and Semantics | `OboFormat` | 81 | 9 | 6 | 2 | 4,695 | [obo-format.md](obo-format.md) |
| OWL 2 RL in RIF (Second Edition) and Dublin Core to PROV Mapping | `OwlRlRif` | 123 | 10 | 2 | 0 | 3,600 | [owl-rl-rif.md](owl-rl-rif.md) |
| POWDER (Formal Semantics, Grouping of Resources, Description Resources) | `Powder` | 92 | 19 | 10 | 1 | 3,647 | [powder.md](powder.md) |
| PROV-N: The Provenance Notation (with PROV-SEM, PROV-Dictionary, PROV-Links) | `ProvN` | 154 | 3 | 7 | 1 | 4,692 | [prov-n.md](prov-n.md) |
| RDF 1.1 Datasets semantics, RDF/JSON, LDP Paging | `RdfMisc` | 116 | 15 | 13 | 0 | 3,437 | [rdf-misc.md](rdf-misc.md) |
| RDF 1.2 concrete syntaxes (N-Triples, N-Quads, Turtle, TriG, XML Syntax, Schema) | `Rdf12Syntax` | 210 | 6 | 18 | 3 | 4,448 | [rdf12-syntax.md](rdf12-syntax.md) |
| RDF Mapping Language (RML) | `Rml` | 211 | 14 | 21 | 2 | 3,971 | [rml.md](rml.md) |
| SHACL Advanced Features (with SHACL JavaScript Extensions) | `ShaclAf` | 147 | 5 | 11 | 0 | 3,335 | [shacl-af.md](shacl-af.md) |
| SHACL 1.2 (Core, SPARQL-Related Features, Node Expressions, Inference Rules) | `Shacl12` | 132 | 13 | 14 | 2 | 3,724 | [shacl12.md](shacl12.md) |
| ShapeMap Structure and Language, and SHACL Compact Syntax | `ShapeSyntax` | 130 | 2 | 5 | 0 | 2,973 | [shape-syntax.md](shape-syntax.md) |
| Web Access Control (with the ACL ontology) and the Solid Protocol | `SolidWac` | 157 | 5 | 12 | 1 | 3,620 | [solid-wac.md](solid-wac.md) |
| SPARQL 1.2 RL and LD Patch | `SparqlRl` | 74 | 8 | 8 | 0 | 4,406 | [sparql-rl.md](sparql-rl.md) |
| SPARQL 1.2 (new and changed parts relative to SPARQL 1.1) | `Sparql12` | 113 | 14 | 19 | 1 | 3,657 | [sparql12.md](sparql12.md) |
| SSSOM and OBO Graphs | `Sssom` | 110 | 12 | 7 | 0 | 4,535 | [sssom.md](sssom.md) |
| Verifiable Credential Data Integrity 1.0 | `VcDataIntegrity` | 108 | 21 | 17 | 0 | 5,087 | [vc-data-integrity.md](vc-data-integrity.md) |
| Bitstring Status List v1.0, DID Resolution, Securing VCs using JOSE and COSE | `VcExtras` | 113 | 16 | 27 | 10 | 3,777 | [vc-extras.md](vc-extras.md) |
| VoID, DQV with DUV, and the vCard Ontology | `VoidDqv` | 69 | 4 | 7 | 0 | 5,728 | [void-dqv.md](void-dqv.md) |
| Web RFCs (URI Template, JSON Canonicalization Scheme, Web Linking, Prefer, PATCH) | `WebRfcs` | 162 | 6 | 10 | 4 | 3,618 | [web-rfcs.md](web-rfcs.md) |
| XPath and XQuery Functions and Operators 3.1 | `XpathFunctions` | 129 | 2 | 22 | 0 | 4,944 | [xpath-functions.md](xpath-functions.md) |
| Basic Formal Ontology (BFO) 2020 | `Bfo` | 647 | 1 | 0 | 3 | 7,243 | [bfo.md](bfo.md) |
| Content Negotiation by Profile | `ConnegProfile` | 88 | 15 | 15 | 0 | 2,533 | [conneg-profile.md](conneg-profile.md) |
| Controlled Identifiers v1.0 | `ControlledIds` | 100 | 14 | 14 | 4 | 2,465 | [controlled-ids.md](controlled-ids.md) |
| DCAT-AP 3.0 (DCAT Application Profile for data portals in Europe) | `DcatAp` | 67 | 12 | 10 | 5 | 3,357 | [dcat-ap.md](dcat-ap.md) |
| Decentralized Identifiers (DIDs) v1.1, with the did:key and did:web methods | `Did11` | 123 | 28 | 25 | 3 | 3,131 | [did11.md](did11.md) |
| Distributed Ontology, Model and Specification Language (DOL) 1.0 | `Dol` | 134 | 3 | 20 | 2 | 4,857 | [dol.md](dol.md) |
| FHIR RDF Representation (HL7 FHIR R5) | `FhirRdf` | 87 | 2 | 16 | 1 | 2,206 | [fhir-rdf.md](fhir-rdf.md) |
| Binary RDF Representation for Publication and Exchange (HDT) | `Hdt` | 87 | 4 | 10 | 1 | 2,294 | [hdt.md](hdt.md) |
| Linked Data Patch Format (LD Patch) | `LdPatch` | 131 | 5 | 6 | 0 | 5,883 | [ld-patch.md](ld-patch.md) |
| Linked Data Modeling Language (LinkML) Specification | `LinkMl` | 103 | 16 | 11 | 2 | 3,428 | [linkml.md](linkml.md) |
| Linked Web Storage Protocol 1.0 and the LWS 1.0 Authentication Suites | `Lws` | 119 | 10 | 13 | 2 | 3,771 | [lws.md](lws.md) |
| The Multibase Data Format | `Multibase` | 46 | 7 | 2 | 1 | 708 | [multibase.md](multibase.md) |
| Nanopublication Guidelines and Trusty URI Specification v1 | `Nanopub` | 69 | 2 | 6 | 0 | 1,762 | [nanopub.md](nanopub.md) |
| OBO Graphs (JSON/YAML) | `OboGraphs` | 56 | 6 | 4 | 0 | 2,327 | [obo-graphs.md](obo-graphs.md) |
| ODRL Formal Semantics | `OdrlSemantics` | 52 | 11 | 4 | 0 | 1,580 | [odrl-semantics.md](odrl-semantics.md) |
| Lexicon Model for Ontologies (OntoLex-lemon) | `Ontolex` | 131 | 6 | 5 | 1 | 3,182 | [ontolex.md](ontolex.md) |
| Dublin Core to PROV Mapping (PROV-DC) | `ProvDc` | 86 | 4 | 3 | 0 | 1,392 | [prov-dc.md](prov-dc.md) |
| RO-Crate Metadata Specification 1.2 | `RoCrate` | 135 | 14 | 14 | 2 | 4,586 | [ro-crate.md](ro-crate.md) |
| Schema.org data model (with conformance, extension mechanism and core data types) | `SchemaOrg` | 38 | 8 | 6 | 0 | 2,515 | [schema-org.md](schema-org.md) |
| Shape Trees Specification | `ShapeTrees` | 102 | 19 | 9 | 0 | 2,457 | [shape-trees.md](shape-trees.md) |
| Access Control Policy (ACP), Solid-OIDC and WebID 1.0 | `SolidAuth` | 83 | 13 | 11 | 3 | 2,484 | [solid-auth.md](solid-auth.md) |
| TREE hypermedia specification (with LDES and Triple Pattern Fragments) | `TreeLdes` | 127 | 17 | 14 | 0 | 3,232 | [tree-ldes.md](tree-ldes.md) |
| Verifiable Credentials JSON Schema, Verifiable Credential Barcodes v1.0, Verifiable Credential Forgery Defense v1.0 | `VcSchemaBarcodes` | 105 | 10 | 18 | 1 | 4,933 | [vc-schema-barcodes.md](vc-schema-barcodes.md) |
| VC API for Lifecycle Management (VCALM) v1.0 | `Vcalm` | 128 | 26 | 18 | 2 | 3,412 | [vcalm.md](vcalm.md) |
| Web of Things (WoT) Thing Description 1.1 | `WotTd` | 152 | 24 | 15 | 4 | 4,569 | [wot-td.md](wot-td.md) |
| **Total** | 105 modules | 12,665 | 755 | 1,054 | 141 | 435,034 | |

Of 14,615 normative items, 12,665 are full, 755 simplified, 1,054 parameters and 141 omitted;
13,719 (94%) are full or parameters. A further 840 rows are marked informative and are not
counted. The counts are taken from the status column of each coverage table.

History. The first round had 32 modules (4,671 items, 3,700 full, 97,032 lines). In December 2026
these had a completion pass and 18 specifications were added (50 modules, 6,981 items, 5,957 full,
213,041 lines). A further round in December 2026 applied the corrections of the second review to
the first 32 modules, completed the 18, and added the 30 modules from `ActivityPub` to
`XpathFunctions` in the table above (RDF 1.2 syntaxes, SPARQL 1.2, SHACL 1.2 and Advanced Features,
N3, RML, GRDDL, POWDER, HTML+RDFa, the Solid, ActivityPub and Linked Data Notifications protocols,
DID Core, Data Integrity and further credential documents, GeoSPARQL, OBO format, SSSOM, the URI,
IRI and language-tag RFCs, XPath functions and others). The observations of these 30 modules
(about 640, of which the translators rated about 130 as possible defects in normative text) have
not been reviewed or tested yet.
A round on 12 December 2026 added 25 modules for 34 further specifications (Controlled Identifiers,
DID 1.1 with did:key and did:web, PROV-DC, ODRL Formal Semantics, LD Patch, further credential
drafts, Linked Web Storage, Content Negotiation by Profile, WoT Thing Description 1.1,
OntoLex-Lemon, HDT, TREE, LDES and Triple Pattern Fragments, Shape Trees, ACP, Solid-OIDC and
WebID, Multibase, the Schema.org data model, LinkML, OBO Graphs, FHIR RDF, nanopublications,
RO-Crate 1.2, DCAT-AP 3.0, OMG DOL and the BFO 2020 axiomatisation; 3,891 items, 2,916 full,
80,307 lines). Their observations have not been reviewed or tested either. ISO/IEC 24707
(Common Logic) was not translated because the official text could not be obtained.

## Checks

- Every file of all 105 modules was recompiled from source in dependency order, module by module,
  with no errors (the modules do not import one another).
- `lake env lean AuditAxiomsSemWebFull.lean` checks every theorem constant in every module
  namespace (44,481, including those Lean generates for definitions): none depends on an axiom
  other than `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`,
  `partial`, `opaque` or `unsafe` occurs. Many example checks use `decide +kernel`, which is
  evaluated by the kernel and adds no axiom.
- Validation is by the documents' own worked examples (and, for JSON-LD, RDFC-1.0, SPARQL and a
  few others, a hand-transcribed sample of official test cases); each coverage file lists which.
- Where an earlier audit finding exists for the area, it is re-stated against the full model
  (for example PROF-1, SHACL-1 to SHACL-4, RS-1, RS-5, SE-1, SE-2, RDFMODEL-4, VOC-1, VOC-5).

## Limits

- A translation is as faithful as its author's reading. Each module was written by one agent
  and checked by compilation, by the examples and by a coordinator spot check; no module has had
  an independent line-by-line review against the specification text.
- "Full" means the definition is transcribed, not that metatheory is proved. Stated theorems
  that are not proved (completeness, decidability, complexity, correspondence theorems,
  termination without fuel) are listed in each coverage file.
- Algorithms run on fuel; sufficiency of the fuel is argued or checked on examples, not proved.
- Parsers for concrete syntaxes now exist for the Turtle family, N-Quads, the OWL functional-style
  and Manchester syntaxes, the SPARQL grammar, ShExC and JSON text; XML and HTML are taken as
  abstract trees, and most parsers are checked on examples, not proved against their grammars.
- Official test suites were sampled by hand, not run in full.
- Each module defines its own RDF terms and OWL syntax; the modules are not yet linked to one
  another (for instance SHACL-SPARQL takes SPARQL evaluation as a parameter instead of using the
  SPARQL module).

## Observations made while translating

Each coverage file ends with an "Observations" section: places where the text is ambiguous,
contradicts itself, or cannot be transcribed as written. These were candidates only when written. All have since been audited independently, the first 524 in one round and the 513 of the December 2026 extension in a second
(review against the text, prior knowledge, tests on real implementations): see
[`../newdefects/README.md`](../newdefects/README.md), which confirms 41 as normative defects,
refutes 83 and corrects several of the ratings below. The ones the translators rated highest:

- OWL 2 RDF-Based Semantics, Table 5.7: read literally, every datatype restriction with a facet
  is unsatisfiable.
- OWL 2 Profiles: section 3.1 lists IrreflexiveObjectProperty as supported in OWL 2 QL; the QL
  grammar has no production for it.
- OWL 2 Mapping to RDF: every ontology annotation is parsed back a second time as an annotation
  assertion on the ontology.
- SPARQL 1.1 Query: `GROUP BY (expr AS ?v)` never binds `?v` in the algebra; a grouped query with
  no aggregate returns no rows; a blank node at the end of a `*` path is a constant in one step
  and a variable in the other.
- SPARQL 1.1 Update: `WITH` is said to be equivalent to `USING` but is defined differently;
  `INSERT DATA { GRAPH <g> {} }` creates `<g>` in the formal model although the prose says not.
- SPARQL 1.1 Entailment Regimes: the canonical-literal requirement cannot hold for ill-typed
  literals; two worked examples do not follow from the stated conditions.
- R2RML: with no join condition, the parent row of a referencing object map is empty under the
  literal text; `rr:defaultgraph` against `rr:defaultGraph`.
- JSON-LD 1.1 API: a term defined as a dependency loses `@protected`; RDF-to-object step 2.4
  with native types skips the language and datatype steps.
- RDFa Core 1.1: lists whose subject is the document are never emitted; `@vocab` on a bare
  element is lost.
- ShEx 2.1: reversed inequalities for length and digit facets; the validation entry point passes
  the shape map where a typing belongs.
- RIF: base terms in BLD omit lists; PRD lets a substitution bind a variable quantified inside
  the formula; the PRD claim that splitting a disjunctive rule is equivalent fails.
- RDF 1.1 Semantics: two "rdfs-valid" triples in the section 9 table are not valid; the
  Appendix D reification non-entailment claim is false.
- RDF 1.2 Semantics (draft): the Appendix B satisfiability proof uses an interpretation that
  does not satisfy graphs with triple terms (the statement itself holds).
- OWL-Time: three link-relation descriptions in section 6 omit clauses of the definitions;
  `MonthOfYear` cannot be used with other calendars as the text says.
- SOSA/SSN: SSN with the OBOE alignment is not OWL 2 DL; a property chain printed in the SSNX
  alignment is absent from the served file.
- ORG and DCAT: domains, ranges and cardinalities in the served ontology files differ from the
  documents.
