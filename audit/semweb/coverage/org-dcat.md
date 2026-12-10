# The Organization Ontology and DCAT version 3: Lean translation coverage

## Documents

* The Organization Ontology, W3C Recommendation 16 January 2014 (editor Dave Reynolds), `https://www.w3.org/TR/vocab-org/`, saved as `$DATA/semweb-audit-scratch/full/org-dcat/src/org.html` (text `org.txt`).
* The ORG ontology file `http://www.w3.org/ns/org` fetched as Turtle (`src/org.ttl`).
* ORG errata `https://www.w3.org/2011/gld/org-errata` (`src/org-errata.html`): four errata (1: the sub-property rows of `org:holds` and `org:heldBy` are removed; 2: typos; 3: diagram labels `hasMember`/`member`; 4: direction in the example of 2.4). They are applied: erratum 1 as `orgDocErrata` / `orgDocCorrected`, erratum 4 in the data of the 2.4 example; errata 2 and 3 change no axiom.
* Data Catalog Vocabulary (DCAT) - Version 3, W3C Recommendation 22 August 2024, `https://www.w3.org/TR/vocab-dcat-3/`, saved as `src/dcat3.html` (text `dcat3.txt`).
* The DCAT ontology file `http://www.w3.org/ns/dcat` fetched as Turtle (`src/dcat.ttl`, 200 KB; it also contains the DCAT 2 history and many annotations) and its DCAT-namespace part (`src/dcat-core.ttl`).
* DCAT errata page: no entry for version 3.
* Lean: `Owl2Verify/SemWeb/Full/OrgDcat.lean` and the parts `Owl2Verify/SemWeb/Full/OrgDcat/{Core,Check,Org,OrgExamples,Dcat,DcatExamples}.lean`. There is no earlier ORG or DCAT audit: `audit/semweb/vocabularies.md` lists "Not reached: SOSA/SSN, ORG, DCAT".
* Scratch material (sources, build scripts, notes) is under `$DATA/semweb-audit-scratch/full/org-dcat/`.

## Summary

* Inventory: 156 items. Full: 122; simplified: 15; parameter: 3; omitted: 16. The omitted items are informative sections without formal content, annotations (labels, comments) and the many prose examples of DCAT that were not encoded.
* Lean: 2538 lines in 7 files, 86 theorems and 16 example graphs (ORG: 142 axioms of the document, 140 after erratum 1, 162 in the file; DCAT: 161 axioms of the document, 134 in the file).
* The three most important limits: (1) the vocabularies are encoded as data in a small OWL ontology type and given an RDF-based semantics, but it is not shown that the ORG and DCAT files have a model (the executable closure is proved sound, not complete: property chains of length 2 only, 12 rounds of fuel, and `owl:sameAs` consequences of functional properties and keys are not derived); (2) datatype value spaces (`xsd:string`, `xsd:decimal`, the date types, `xsd:hexBinary`) and the SPDX checksum algorithm individuals are a parameter or a lexical approximation, and the external vocabularies (PROV-O, SKOS, FOAF, Dublin Core, vCard, GoodRelations, SPDX) are used only through the axioms the two documents state about them; (3) the usage constraints that DCAT states in prose (series, versions, landing pages, licences, records, periods) are checks over a closed-world reading and several are my reading of the sentence (versions chains are acyclic, series date range), not a numbered rule.
* Possible new specification defects found while translating: Observations 1 (ORG domain and range of `hasUnit`, `unitOf`, `hasRegisteredSite` differ between document and file and the file contradicts 5.2.3), 12 and 13 (DCAT file adds cardinalities and domains that the document says DCAT does not specify), 9, 10 and 11 (statements of the document that the file lacks, among them `qualifiedRelation` sub-property of `prov:qualifiedInfluence`).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, 1 | Introduction, status, vocabulary overview, Figures | - | omitted | no formal content |
| 1.1 | Example: Cabinet Office organizational structure | `ex11`, `ex11_entailed`, `ex11_formal_inferred_by_file`, `ex11_constraint_reading`, `ex11Typed_clean_doc` | simplified | the Turtle has a stray full stop, an undefined prefix and an untyped post (Observation 2); encoded as intended; entailments checked with the file and the corrected document |
| 2.1 | Organizational structure examples (sub-organizations, units) | `ex11` (hasUnit/unitOf only) | omitted | the further Turtle snippets of 2.1 are not encoded |
| 2.2 | Direct membership relation (`headOf`) | `exHeadOf`, `exHeadOf_entails` | full | uses the rule on `org:Head` |
| 2.2 | Membership n-ary relationship (Jo as CTO) | `exMembership`, `exMembership_rules`, `exMembership_closure`, `exMembership_clean`, `membership_two_members_violates` | full | functionality of `org:member` checked as constraint |
| 2.2 | Posts | `exPost`, `exPost_rules`, `holds_memberOf_only_by_rule` | full | |
| 2.2 | The four SPARQL CONSTRUCT rules (membership to `memberOf`, `roleProperty`, `holds`/`postIn` to `memberOf`, post to Membership) | `ruleMembershipMemberOf`, `ruleRoleProperty`, `ruleHoldsPostIn`, `ruleHoldsPostMembership`, `orgRules`, `orgClosure` | simplified | the rules are executable functions, applied once; they are not derived from the axioms (Observation 5); fresh blank nodes are labelled `post-m<i>` |
| 2.3 | Location information examples (sites, addresses) | `location_range` | omitted | only the range of `org:location` is checked; the Turtle examples are not encoded |
| 2.4 | Organizational history (merger, rebranding) | `ex24`, `ex24_chain`, `ex24_construct_agrees` | full | data as corrected by erratum 4; the chain `resultedFrom / originalOrganization` gives `prov:wasDerivedFrom`; the CONSTRUCT of the text agrees (`constructDerived`) |
| 2.5 | Notes on modelling style | - | omitted | non-normative advice |
| 3 | Conformance clause 1: ORG terms are used consistently with their declared semantics | `OrgConformant`, `Conformant` | simplified | read as: the graph has a model together with the vocabulary axioms (`Consistent`); not decidable by the executable checks, which are the constraint reading (`checkAll`) |
| 3 | Conformance clause 2: use ORG rather than other vocabularies "where it could reasonably be used" | - | omitted | a judgement, no formal content |
| 3 | An ORG profile adds constraints; conformance to a profile implies conformance to ORG | `Profile`, `Profile.Conforms`, `orgProfile_conforms_org`, `Profile.conforms_base` | full | extra axioms, required terms and controlled values; access-mechanism requirements are not data |
| 4 | Namespace table | `orgPrefixes` | full | |
| 5.1 | Index of classes (9) and properties (35) | `orgClasses`, `orgProperties`, `index_declared`, `index_complete`, `index_sizes` | full | the index equals the declared terms of the document and of the file |
| 5.2-5.6 | Labels, definitions, usage notes and `skos:definition`-style annotations of every term | - | omitted | annotations without formal content |
| 5.2.1 | `org:Organization` equivalent to `foaf:Organization`, sub-class of `foaf:Agent` | `docOrganization` | full | |
| 5.2.1 | `transitiveSubOrganizationOf`: transitive, "super property of" `subOrganizationOf` | `docOrganizationProps` | full | reading in Observation 6 |
| 5.3.4 | Property restrictions and cardinality of `org:Membership` (member, organization, role) | `docMembership` | full | domain, range and functionality of `org:member` and `org:organization` stated by the document (`.functional`); checked as constraint |
| 5.5.1 | `OrganizationalCollaboration`: members are organizations | `collaboration_members`, `docHistory` | full | file adds equivalence (Observation 7) |
| 2.4, 5.6 | Property chain axiom `resultedFrom o originalOrganization` sub-property of `prov:wasDerivedFrom` | `orgChainAxiom` | full | length 2 |
| file | 162 axioms of `org.ttl` in the data type | `orgFile` | full | classes and properties as declared; `org:Head`, `hasKey`, disjointness, collaboration equivalence |
| file | Document and file compared: the file entails every axiom of the corrected document | `doc_covered`, `file_entails_orgDocCorrected`, `docNotInFile_eq`, `file_entails_doc_hasUnit_domain`, `file_entails_doc_unitOf_range`, `file_entails_doc_hasRegisteredSite_domain` | full | proved; the three domain/range statements are entailed only in the narrower file form (Observation 1) |
| file | Statements only in the file | `fileNotInDoc`, `fileNotInDoc_length` | full | 18 axioms: stated and counted |
| file | Inverse pairs of the file | `inversePairs`, `inversePairs_count` | full | 9 pairs |
| file | Erratum 1 already applied by the file | `file_applies_erratum1`, `orgDocErrata` | full | |
| 2.2 | "There are no disjointness constraints precluding an application of ORG from treating an entity as both a `org:Post` and an `org:Organization`" | `post_not_disjoint` | full | no disjointness axiom of the file mentions `org:Post`; the file states ten disjointness axioms among the five other backbone classes (`backbone_disjoint`) |
| 5.2.1 | Class `org:Organization`: declaration, sub-class and equivalence axioms | `docOrganization` | full |  |
| 5.2.2 | Class `org:FormalOrganization`: declaration, sub-class and equivalence axioms | `docUnits` | full | sub-class of Organization; GoodRelations `gr:BusinessEntity` as sub-class stated |
| 5.2.3 | Class `org:OrganizationalUnit`: declaration, sub-class and equivalence axioms | `docUnits` | full |  |
| 5.3.4 | Class `org:Membership`: declaration, sub-class and equivalence axioms | `docMembership` | full |  |
| 5.3.5 | Class `org:Role`: declaration, sub-class and equivalence axioms | `docMembership` | full |  |
| 5.3.6 | Class `org:Post`: declaration, sub-class and equivalence axioms | `docPost` | full | file: not disjoint from Organization (`post_not_disjoint`) |
| 5.4.1 | Class `org:Site`: declaration, sub-class and equivalence axioms | `docSite` | full |  |
| 5.5.1 | Class `org:OrganizationalCollaboration`: declaration, sub-class and equivalence axioms | `docHistory` | full |  |
| 5.6.1 | Class `org:ChangeEvent`: declaration, sub-class and equivalence axioms | `docHistory` | full |  |
| 5.2.1 | Property `org:subOrganizationOf`: domain, range, inverse, sub-property statements | `docOrganizationProps` | full |  |
| 5.2.1 | Property `org:transitiveSubOrganizationOf`: domain, range, inverse, sub-property statements | `docOrganizationProps` | full | "transitive super property of" read as transitive plus super-property (Observation 6) |
| 5.2.1 | Property `org:hasSubOrganization`: domain, range, inverse, sub-property statements | `docOrganizationProps` | full |  |
| 5.2.1 | Property `org:purpose`: domain, range, inverse, sub-property statements | `docOrganizationProps` | full | usage note recommends a controlled vocabulary; no formal content |
| 5.2.1 | Property `org:classification`: domain, range, inverse, sub-property statements | `docOrganizationProps` | full | file declares an object property; document an RDF property |
| 5.2.1 | Property `org:identifier`: domain, range, inverse, sub-property statements | `docOrganizationProps` | full | file adds `hasKey` |
| 5.2.1 | Property `org:linkedTo`: domain, range, inverse, sub-property statements | `docOrganizationProps` | full |  |
| 5.2.3 | Property `org:hasUnit`: domain, range, inverse, sub-property statements | `docUnits` | full | document domain `Organization`, file `FormalOrganization` (Observation 1); entailed by file only in the narrowed form |
| 5.2.3 | Property `org:unitOf`: domain, range, inverse, sub-property statements | `docUnits` | full | document range `Organization`, file `FormalOrganization` (Observation 1) |
| 5.3.1 | Property `org:memberOf`: domain, range, inverse, sub-property statements | `docMember` | full |  |
| 5.3.2 | Property `org:hasMember`: domain, range, inverse, sub-property statements | `docMember` | full |  |
| 5.3.3 | Property `org:headOf`: domain, range, inverse, sub-property statements | `docMember` | full |  |
| 5.3.4 | Property `org:member`: domain, range, inverse, sub-property statements | `docMembership` | full |  |
| 5.3.4 | Property `org:organization`: domain, range, inverse, sub-property statements | `docMembership` | full |  |
| 5.3.4/5.3.5 | Property `org:role`: domain, range, inverse, sub-property statements | `docMembership` | full |  |
| 5.3.4/5.3.5 | Property `org:roleProperty`: domain, range, inverse, sub-property statements | `docMembership` | full | document: used by a rule of 2.2 (rule coded, not derivable from the axioms); file types it as annotation property |
| 5.3.4 | Property `org:memberDuring`: domain, range, inverse, sub-property statements | `docMembership` | full | no range stated in either source |
| 5.3.4 | Property `org:remuneration`: domain, range, inverse, sub-property statements | `docMembership` | full |  |
| 5.3.4 | Property `org:hasMembership`: domain, range, inverse, sub-property statements | `docMembership` | full |  |
| 5.3.6 | Property `org:holds`: domain, range, inverse, sub-property statements | `docPost` | full | erratum 1: the sub-property row of the document is removed (`orgDocErrata`) |
| 5.3.6 | Property `org:heldBy`: domain, range, inverse, sub-property statements | `docPost` | full | erratum 1: the sub-property row of the document is removed |
| 5.3.6 | Property `org:postIn`: domain, range, inverse, sub-property statements | `docPost` | full |  |
| 5.3.6 | Property `org:hasPost`: domain, range, inverse, sub-property statements | `docPost` | full |  |
| 5.3.7 | Property `org:reportsTo`: domain, range, inverse, sub-property statements | `docReportsTo` | full |  |
| 5.4.1 | Property `org:siteAddress`: domain, range, inverse, sub-property statements | `docSite` | full |  |
| 5.4.1 | Property `org:hasSite`: domain, range, inverse, sub-property statements | `docSite` | full |  |
| 5.4.1 | Property `org:siteOf`: domain, range, inverse, sub-property statements | `docSite` | full |  |
| 5.4.1 | Property `org:hasPrimarySite`: domain, range, inverse, sub-property statements | `docSite` | full |  |
| 5.4.1 | Property `org:hasRegisteredSite`: domain, range, inverse, sub-property statements | `docSite` | full | document domain `Organization`, file `FormalOrganization` (Observation 1) |
| 5.4.1 | Property `org:basedAt`: domain, range, inverse, sub-property statements | `docSite` | full |  |
| 5.4.2 | Property `org:location`: domain, range, inverse, sub-property statements | `docSite` | full | range `xsd:string` is a datatype range; value space is the `Datatypes` parameter |
| 5.6.1 | Property `org:originalOrganization`: domain, range, inverse, sub-property statements | `docHistory` | full | sub-property of `prov:used`; the chain axiom of 2.4/5.6 is `orgChainAxiom` |
| 5.6.1 | Property `org:changedBy`: domain, range, inverse, sub-property statements | `docHistory` | full |  |
| 5.6.1 | Property `org:resultedFrom`: domain, range, inverse, sub-property statements | `docHistory` | full | sub-property of `prov:wasGeneratedBy`; first element of the chain axiom |
| 5.6.1 | Property `org:resultingOrganization`: domain, range, inverse, sub-property statements | `docHistory` | full |  |
| 1, 2 | Introduction, motivation for change, status | - | omitted | no formal content |
| 3.1, 3.2 | Namespace tables (17 normative prefixes, 8 non-normative) | `dcatPrefixes`, `dcatPrefixesNonNormative` | full | |
| 4 | Conformance: access to data is organised into datasets, distributions, data services and dataset series | - | omitted | describes the practice of a catalogue, no formal content |
| 4 | Conformance: an RDF description of the catalogue, resources and distributions is available and uses DCAT terms where suitable | - | omitted | not decidable on a graph (depends on "metadata fields held in the catalogue") |
| 4 | Conformance: DCAT classes and properties are used consistently with their declared semantics | `DcatConformant`, `Conformant` | simplified | read as: the graph has a model together with the vocabulary axioms; the executable checks are the constraint reading |
| 4 | Conformance: additional non-DCAT metadata may be included | `Conformant` | full | nothing forbids extra triples (conformance is monotone in the data) |
| 4 | A DCAT profile adds constraints; conformance to a profile implies conformance to DCAT | `Profile`, `dcatProfile_conforms_dcat`, `Profile.conforms_base` | full | extra axioms, required terms, controlled values; access mechanisms not data |
| 5 | Vocabulary overview, figures, recommendations | - | omitted | non-normative; see next row for the blank-node recommendation |
| 5.2 | Recommendation to identify distributions and similar resources by URIs, not blank nodes | `blankNodeWarnings` | simplified | warning for blank-node resources of the classes of DCAT; a SHOULD, not an error (Observation 17) |
| 6 | Classes and properties of 6.3 to 6.17 as statements (domains, ranges, sub-properties, equivalences) | `docCatalog`, `docResource`, `docDataset`, `docDistribution`, `docOther`, `dcatDocDcat`, `dcatDocExternal`, `dcatDoc` | full | 161 axioms; statements about external terms (`dcterms:*`, `foaf:*`, `prov:*`, `vcard:*`, `time:*`) are included where the tables state them, as sub-properties, domains and ranges of DCAT usage |
| 6.1 | Labels, definitions, usage notes, "see also" lists and annotations of every term | - | omitted | annotations without formal content |
| 6.3.1 | `foaf:homepage` "MUST be unique and precisely identify the Web-page" (inverse functional) | `ifpFunctionalViolations`, `homepage_ifp` | full | |
| 6.4 | Cataloged resources SHOULD be listed in a catalogue | `notInCatalog`, `exSeries_members_not_in_catalog` | full | reported as a warning |
| 6.4.17 | Landing page: usage constraints stated in the prose | `landingPageViolations`, `exLanding_ok` | simplified | the prose checks that can be stated over a graph; reading in Observation 17 |
| 6.4.19, 6.8.5 | Licence statements of a resource and of its distributions MUST NOT conflict | `licenseConflicts`, `exRights_blank_nodes` | simplified | conflict read as: different licences on a dataset and its distribution; the document gives no formal rule |
| 6.5.5 | Catalogue record: at most one `foaf:primaryTopic` | `recordViolations`, `exRecord_ok`, `record_primaryTopic_document_vs_file` | full | document: functional; file: exactly one and all values Resource (Observation 12) |
| 6.6.3, 6.7, 12 | Dataset series: members, `inSeries` range, series date and first/last | `seriesLinkViolations`, `seriesDateViolations`, `exSeries_ok`, `exSeriesDates_ok`, `inSeries_range_document_only` | simplified | the date relation between a series and its members is my reading (Observation 15) |
| 6.4.24-6.4.28, 11 | Versions: `previousVersion` chains, `hasVersion`, `hasCurrentVersion`, replaces | `versionChainCycles`, `currentVersion_sub_hasVersion`, `exVersions_ok`, `exVersions_negative`, `exReplaces` | simplified | acyclicity of version chains is my reading of "chain" (Observation 19) |
| 6.8.9 | `dcat:accessURL` matches the property chain `accessService / endpointURL` | `accessURLChain` | full | chain of length 2, in the closure |
| 6.8.12 | `dcat:byteSize` range `xsd:nonNegativeInteger` | `byteSize_accepts_strings` | parameter | value space is the `Datatypes` oracle; `basicDatatypes` is a lexical approximation (see test) |
| 6.8.20, 6.17 | Checksum: algorithm in `spdx:ChecksumAlgorithm` individuals; value lowercase hexadecimal | `checksumViolations`, `checksum_checks` | parameter | the algorithm IRIs are a parameter `algs`; hexadecimal checked lexically |
| 6.15 | PeriodOfTime: start/end, open periods, `time:hasBeginning` | `periodViolations`, `exTemporal_ok`, `startDate_wrong_datatype`, `exTemporalResolution` | simplified | |
| 6.16 | Location: bbox, centroid (datatype `gsp:wktLiteral`/`gsp:gmlLiteral`) | `docOther` | parameter | the literal datatypes of GeoSPARQL are not modelled |
| 7 | Table of inverse properties (11 rows) | `inverseTable`, `inverseTableAxioms`, `inverse_table_vs_file`, `inverse_table_sizes`, `inverses_undeclared` | full | 5 of the 11 inverses are of external properties; six inverse properties are used but not declared in the file (Observation 16) |
| 7 | Inverse properties MUST NOT replace the forward statement ("cannot be used to replace") | `inverseReplacementViolations`, `exVersions_negative` | full | |
| 8 | Dereferenceable identifiers | - | omitted | HTTP behaviour |
| 9 | Licence and rights statements | `licenseConflicts`, `exRights_blank_nodes` | simplified | see 6.4.19 |
| 10 | Time and space | `exTemporal`, `exTemporalResolution`, `spatialResolution_double`, `startDate_wrong_datatype` | simplified | Examples 21-23 and 27 (periods, periodicity, resolution) encoded; the polygon, centroid and bounding-box examples (28-32) are omitted |
| 11 | Versioning: relations between versions, version information, life cycle, complementary approaches | `exVersions`, `exReplaces`, `versionChainCycles` | simplified | 11.3 and 11.4 are prose; "Catalog Records and Distributions can be versioned" conflicts with their not being resources (Observation 19) |
| 12 | Dataset series: specification, metadata, existing implementations | `exSeries`, `exSeriesDates`, `exSeries_members_not_in_catalog` | simplified | Example 37 lists only series in the catalogue (Observation 18) |
| 13 | Data citation | - | omitted | prose, no formal content |
| 14 | Quality information (examples 41-52) | - | omitted | prose and examples not encoded |
| 15 | Qualified relations (examples 53 and 54) | `exQualified`, `exQualified_ok` | full | the `qualifiedRelation` sub-property entailment holds only with the document's statements (`dcatCheckOnt`), not with the file |
| 16, 17, 18 | Profiles guidance, security, accessibility | - | omitted | prose |
| App. A | Acknowledgements, change history, examples C.x, schema.org alignment | - | omitted | non-normative; alignment table is annotation-level |
| App. C, 5, 6, 9-12 | Examples 1-6, 9, 10, 12, 19, 21-23, 27, 33, 34, 37, 38, 40, 53, 54, 61-64 (catalogue, themes, record, landing page, service, blank-node distribution, periods, versions, series, qualified relations, services, packaging) | `exBasic`, `exThemes`, `exRecord`, `exLanding`, `exService`, `exCourts`, `exRights`, `exTemporal`, `exTemporalResolution`, `exVersions`, `exReplaces`, `exSeries`, `exSeriesDates`, `exQualified`, `exPackaged` | simplified | the other examples (7, 8, 11, 13-18, 20, 24-26, 28-32, 35, 36, 39, 41-52, 55-60) are not encoded; Example 61 as printed violates the file's domains (`exCourts_violates`, Observation 13) |
| file | 134 axioms of `dcat.ttl` (DCAT namespace part) in the data type | `dcatFile` | full | |
| file | Document and file compared | `docNotInFile_eq`, `fileNotInDoc_length`, `terms_declared`, `file_declares_only_document_terms`, `term_counts` | full | 7 statements of the document missing from the file, 17 axioms in the file not in the document, stated and proved |
| file | Sub-class and sub-property statements of the document derivable from the file | `catalog_subclass_resource`, `series_subclass_resource`, `currentVersion_sub_hasVersion`, `dataset_sub_hasPart`, `distribution_sub_relation` | full | `currentVersion_sub_hasVersion` uses the `pav` equivalence |
| 6.3 | Class `dcat:Catalog`: super-classes and statements | `docCatalog` | full | sub-class of Dataset stated in the document and the file |
| 6.4 | Class `dcat:Resource`: super-classes and statements | `docResource` | full |  |
| 6.5 | Class `dcat:CatalogRecord`: super-classes and statements | `docDataset` | full | file: `primaryTopic` exactly 1 and all values Resource; document: at most one (Observation 12) |
| 6.6 | Class `dcat:Dataset`: super-classes and statements | `docDataset` | full |  |
| 6.7 | Class `dcat:DatasetSeries`: super-classes and statements | `docDataset` | full |  |
| 6.8 | Class `dcat:Distribution`: super-classes and statements | `docDistribution` | full |  |
| 6.9 | Class `dcat:DataService`: super-classes and statements | `docDistribution` | full |  |
| 6.13 | Class `dcat:Relationship`: super-classes and statements | `docOther` | full | document: sub-class of `prov:EntityInfluence`; the file lacks it (Observation 9) |
| 6.14 | Class `dcat:Role`: super-classes and statements | `docOther` | full |  |
| 6.3 | Property `dcat:themeTaxonomy`: domain, range, sub-property, equivalence and chain statements | `docCatalog` | full |  |
| 6.3 | Property `dcat:resource`: domain, range, sub-property, equivalence and chain statements | `docCatalog` | full |  |
| 6.3 | Property `dcat:dataset`: domain, range, sub-property, equivalence and chain statements | `docCatalog` | full |  |
| 6.3 | Property `dcat:service`: domain, range, sub-property, equivalence and chain statements | `docCatalog` | full |  |
| 6.3 | Property `dcat:catalog`: domain, range, sub-property, equivalence and chain statements | `docCatalog` | full |  |
| 6.3 | Property `dcat:record`: domain, range, sub-property, equivalence and chain statements | `docCatalog` | full |  |
| 6.4.3 | Property `dcat:contactPoint`: domain, range, sub-property, equivalence and chain statements | `docResource` | full |  |
| 6.4.12 | Property `dcat:theme`: domain, range, sub-property, equivalence and chain statements | `docResource` | full |  |
| 6.4.15 | Property `dcat:qualifiedRelation`: domain, range, sub-property, equivalence and chain statements | `docResource` | full | document: sub-property of `prov:qualifiedInfluence`; the file lacks it (Observation 9) |
| 6.4.16 | Property `dcat:keyword`: domain, range, sub-property, equivalence and chain statements | `docResource` | full |  |
| 6.4.17 | Property `dcat:landingPage`: domain, range, sub-property, equivalence and chain statements | `docResource` | full |  |
| 6.4.24 | Property `dcat:previousVersion`: domain, range, sub-property, equivalence and chain statements | `docResource` | full | equivalent to `pav:previousVersion`, sub-property of `prov:wasRevisionOf` |
| 6.4.25 | Property `dcat:hasVersion`: domain, range, sub-property, equivalence and chain statements | `docResource` | full |  |
| 6.4.26 | Property `dcat:hasCurrentVersion`: domain, range, sub-property, equivalence and chain statements | `docResource` | full | sub-property of `dcat:hasVersion` only via the `pav` equivalence (`currentVersion_sub_hasVersion`) |
| 6.4.28 | Property `dcat:version`: domain, range, sub-property, equivalence and chain statements | `docResource` | full | document range Literal; file has none (Observation 11) |
| 6.4.31 | Property `dcat:first`: domain, range, sub-property, equivalence and chain statements | `docResource` | full | definition wording versus Example 38 (Observation 15) |
| 6.4.32 | Property `dcat:last`: domain, range, sub-property, equivalence and chain statements | `docResource` | full | definition wording versus Example 38 (Observation 15) |
| 6.4.33 | Property `dcat:prev`: domain, range, sub-property, equivalence and chain statements | `docResource` | full |  |
| 6.6.1 | Property `dcat:distribution`: domain, range, sub-property, equivalence and chain statements | `docDataset` | full |  |
| 6.6.3 | Property `dcat:inSeries`: domain, range, sub-property, equivalence and chain statements | `docDataset` | full | document range DatasetSeries; file lacks it (Observation 10) |
| 6.6.5 | Property `dcat:spatialResolutionInMeters`: domain, range, sub-property, equivalence and chain statements | `docDataset` | full | range decimal in 6.6.5, "decimal or double" in 6.8.13 (Observation 14) |
| 6.6.7 | Property `dcat:temporalResolution`: domain, range, sub-property, equivalence and chain statements | `docDataset` | full |  |
| 6.8.9 | Property `dcat:accessURL`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full | chain `accessService / endpointURL` (`accessURLChain`) |
| 6.8.10 | Property `dcat:accessService`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full |  |
| 6.8.11 | Property `dcat:downloadURL`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full |  |
| 6.8.12 | Property `dcat:byteSize`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full |  |
| 6.8.16 | Property `dcat:mediaType`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full |  |
| 6.8.18 | Property `dcat:compressFormat`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full | file adds domain Distribution and sub-property of `dcterms:format` (Observation 13) |
| 6.8.19 | Property `dcat:packageFormat`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full | file adds domain Distribution and sub-property of `dcterms:format` (Observation 13) |
| 6.9.1 | Property `dcat:endpointURL`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full | file adds domain DataService (Observation 13) |
| 6.9.2 | Property `dcat:endpointDescription`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full | file adds domain DataService (Observation 13) |
| 6.9.3 | Property `dcat:servesDataset`: domain, range, sub-property, equivalence and chain statements | `docDistribution` | full | file adds domain DataService (Observation 13) |
| 6.13.2 | Property `dcat:hadRole`: domain, range, sub-property, equivalence and chain statements | `docOther` | full |  |
| 6.15.2 | Property `dcat:startDate`: domain, range, sub-property, equivalence and chain statements | `docOther` | full | file range Literal, document the four date datatypes |
| 6.15.3 | Property `dcat:endDate`: domain, range, sub-property, equivalence and chain statements | `docOther` | full | file range Literal, document the four date datatypes |
| 6.16.2 | Property `dcat:bbox`: domain, range, sub-property, equivalence and chain statements | `docOther` | full | file adds domain Location, the document says DCAT properties have no specified domains (Observation 13) |
| 6.16.3 | Property `dcat:centroid`: domain, range, sub-property, equivalence and chain statements | `docOther` | full | file adds domain Location (Observation 13) |

## Validation

* Every Lean file compiles with no error and no `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` or `opaque`; the checks use `decide +kernel`. `#print axioms` on the 83 non-private theorems (86 including 3 private helper lemmas) lists only `propext`, `Classical.choice`, `Quot.sound` or fewer (checked: no `sorryAx`, only those three axioms).
* Proved, not only tested: soundness of the executable closure (`closure_sound`, `closureNoDR_sound`, `closureS_sound`: every derived triple is entailed by the graph and the ontology in the RDF-based semantics of `Axiom.Sat`); the ORG file entails every axiom of the corrected ORG document (`file_entails_orgDocCorrected`); the exact differences between document and file for ORG (3 document statements narrowed, 18 file-only axioms) and DCAT (7 and 17); term counts and the equality of the indices with the declared terms; `hasCurrentVersion` is a sub-property of `hasVersion` through the `pav` equivalence.
* Examples: the examples of ORG 1.1, 2.2 (three), 2.4 and of DCAT (Examples 1-6, 9, 10, 12, 19, 21-23, 27, 33, 34, 37, 38, 40, 53, 54, 61-64) are encoded as graphs; positive examples pass `checkAll` (domains, ranges, restrictions, functional, inverse functional, keys, disjointness) and the DCAT checks, and the entailments listed in the text are derived; negative variants (two members, cyclic version chain, inverse without forward statement, wrong date datatype, uppercase checksum) are reported.
* Documents against ontology files: the file is compared with the document axiom by axiom for both vocabularies (Observations below).

## Stated claims not proved

* That `orgFile` or `dcatFile` has a model (`Consistent`): not proved. Soundness of the closure gives that derived triples are entailed; completeness of the closure is not claimed.
* Consequences of functional and inverse functional properties, keys and disjointness (identity of individuals, inconsistency) are checked as closed-world constraints (distinct names are reported), not derived as `owl:sameAs` or inconsistency.
* Property chains of length greater than 2 are not handled by the closure (none occurs in ORG or DCAT).
* The SPARQL rules of ORG 2.2 are executable functions; they are not derived from the ontology axioms and `org:roleProperty` is not given a semantics in the data type beyond the rule.
* "Version chains are acyclic", the series date relations and the licence conflict check are my readings of prose, not numbered rules.
* The datatype value spaces and the SPDX checksum algorithm individuals are a parameter or a lexical approximation (`Datatypes`, `algs`); GeoSPARQL literal datatypes are not modelled.
* The ontology of the external vocabularies (PROV-O, SKOS, FOAF, Dublin Core, vCard, ODRL, GoodRelations, SPDX) is not included beyond the statements ORG and DCAT make about their terms; entailments that need them (for example `prov:Entity` typing of datasets) are not derived.

## Observations

Each observation: quote, choice made in the translation; no earlier audit of ORG or DCAT exists, so none of them was reported before.

1. **ORG: domains and ranges of `hasUnit`, `unitOf`, `hasRegisteredSite` differ (possible specification defect).** Document 5.2.3 gives `org:hasUnit` domain `org:Organization`, `org:unitOf` range `org:Organization` and 5.4.1 gives `org:hasRegisteredSite` domain `org:Organization`; the file says `org:FormalOrganization` for all three. With the file, anything that has a unit, and anything that is the target of `unitOf`, is a `FormalOrganization`, which contradicts 5.2.3 ("the unit would not be regarded as a legal entity" and "Units can be large and complex containing other Units"). Choice: `orgDoc` keeps the document, `orgFile` the file; the file entails the document only in the narrower form (`docNotInFile_eq`, `ex11_formal_inferred_by_file`). Not in an earlier audit.
2. **ORG: Example 1.1 is not valid Turtle and not conformant.** A full stop after the post label, the prefix `central-government:` is not declared, and `post246` is never typed `org:Post` (it is only inferred from `postIn`). Choice: encoded as intended (`ex11`); the constraint reading reports the untyped post (`ex11_constraint_reading`), the entailment reading infers the types (`ex11_entailed`). Not in an earlier audit.
3. **ORG: 2.4 example result has the wrong direction (erratum 4, accepted).** The text states that the CONSTRUCT over `regorgMay2010` (original organization DfE, resulting organization DCSF) results in `DfE prov:wasDerivedFrom DCSF`; the chain `resultedFrom / originalOrganization` gives `DCSF prov:wasDerivedFrom DfE`, as the erratum says. Choice: the corrected direction is encoded and proved (`ex24_chain`, `ex24_construct_agrees`); the wrong direction is not derived (the second conjunct of `ex24_chain`).
4. **ORG: erratum 1.** "Erroneous sub-property axioms for org:holds/heldBy": the rows `subPropertyOf: org:memberOf` and `org:hasMember` are removed; the file already omits them (`file_applies_erratum1`). Choice: `orgDoc` as published, `orgDocCorrected` after the erratum; comparisons use the corrected one.
5. **ORG: `org:roleProperty`.** The file types it as an annotation property; 2.2 gives it a meaning by a SPARQL rule, which cannot be derived from axioms. Choice: the rule is coded (`ruleRoleProperty`) and the file's assertion `org:Head roleProperty headOf` is kept as data.
6. **ORG: "Transitive super property of: org:subOrganizationOf".** Read as: `transitiveSubOrganizationOf` is a transitive property and a super-property of `subOrganizationOf`; the usage note adds that the transitive closure "could contain additional assertions". Choice: transitive plus `subPropertyOf`.
7. **ORG: file-only axioms.** `hasKey` on `org:identifier` for `Organization`, ten disjointness axioms among the backbone classes, the equivalence defining `OrganizationalCollaboration`, the individual `org:Head`, the kind of `org:classification` (an object property in the file, an RDF property in the document), and declarations (the document says `rdf:Property`, the file object property). Choice: all in `orgFile`; `fileNotInDoc` lists them (18). `org:memberDuring` has no range in either source.
8. **ORG: no disjointness for `org:Post`.** 2.2 says there are no disjointness constraints precluding treating an entity as both Post and Organization; the file agrees (`post_not_disjoint`). Choice: encoded exactly as that statement about the file.
9. **DCAT: statements of the document missing from the file.** 6.15 / 6.13: `dcat:qualifiedRelation` sub-property of `prov:qualifiedInfluence`, and `dcat:Relationship` sub-class of `prov:EntityInfluence`; the entailment the text of 15.2 relies on does not hold with the file (`exQualified_ok`, last two conjuncts). Choice: `dcatCheckOnt` adds the missing statements for validation; `docNotInFile_eq` lists them.
10. **DCAT: `dcat:inSeries` range.** 6.6.3 gives range `dcat:DatasetSeries`; the file has none (`inSeries_range_document_only`).
11. **DCAT: `dcat:version` range.** The document gives range `rdfs:Literal`; the file has none; the file gives `startDate` and `endDate` only the range `rdfs:Literal` where the document lists four date datatypes (`startDate_wrong_datatype`).
12. **DCAT: catalogue record cardinality (possible specification defect).** 6.5.5: "each catalog record can have at most one primary topic"; the file states `foaf:primaryTopic` exactly 1 and all values `dcat:Resource` on `dcat:CatalogRecord`, which makes a record without topic inconsistent. Choice: `dcatDoc` keeps functional; `dcatFile` the file's restrictions (`record_primaryTopic_document_vs_file`).
13. **DCAT: domains the document says it does not specify (possible specification defect).** The note of 6 states that the properties defined by DCAT do not have specified domains; the file gives domains: `dcat:bbox` and `dcat:centroid` (Location), `dcat:servesDataset`, `dcat:endpointURL`, `dcat:endpointDescription` (DataService), `dcat:compressFormat`, `dcat:packageFormat` (Distribution, with sub-property of `dcterms:format`). Appendix example 61 types a dataset with `endpointURL`/`servesDataset` and so violates the file (`exCourts_violates`). Choice: both are kept; the example is reported as violating the file.
14. **DCAT: `dcat:spatialResolutionInMeters`.** 6.6.5 range `xsd:decimal`; 6.8.13 says "xsd:decimal or xsd:double" and the example uses a double (`spatialResolution_double`). Choice: range `xsd:decimal` as in the term definition; the double example is reported.
15. **DCAT: `dcat:first`/`dcat:last` wording.** The definition says the resource "to which the current resource belongs" while Example 38 uses them on the series itself. Choice: the encoding follows the example. The series date relation (issued earliest of members, modified latest) is my reading of 12.2.
16. **DCAT: inverse properties.** The table of 7 has 11 rows, 5 of them for external properties (the file states 6); six inverse properties used in `owl:inverseOf` (`isDistributionOf`, `inCatalog`, `next`, `nextVersion`, `isVersionOf`, `seriesMember`) are not declared in the file (`inverses_undeclared`). Choice: declared in the document encoding only as inverse axioms (`inverseTableAxioms`).
17. **DCAT: Turtle and style of examples.** Example 40 has a comma where a semicolon belongs; Examples 19, 20 and 24 use blank-node distributions against the 5.2 recommendation; `dcat:landingPage` and licence usage notes are prose that I read as the checks `landingPageViolations`, `licenseConflicts`. Choice: examples encoded as intended.
18. **DCAT: Example 37.** Lists only the series in the catalogue, against the SHOULD that every dataset is listed (`exSeries_members_not_in_catalog`).
19. **DCAT: versioning of records and distributions.** 11 says that catalogue records and distributions can be versioned, but they are not `dcat:Resource`s and the version properties have domain `dcat:Resource`. Version chains are checked for cycles only (my reading).
20. **DCAT: errata.** The DCAT 3 errata page has no entry; nothing to apply.
