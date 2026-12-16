# RDF Schema 1.1: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| RDF Schema 1.1 | W3C Recommendation 25 February 2014 (status update 1 Dec 2023) | https://www.w3.org/TR/rdf-schema/ | `$DATA/semweb-audit-scratch/full/rdf-schema/src/rdf-schema.html` (text: `rdf-schema.txt`) |
| Namespace document rdfs: | served as Turtle (content negotiation), fetched 11 Dec 2026 | http://www.w3.org/2000/01/rdf-schema | `.../src/rdfs.ttl` |
| Namespace document rdf: | served as Turtle, `dc:date "2019-12-16"`, fetched 11 Dec 2026 | http://www.w3.org/1999/02/22-rdf-syntax-ns | `.../src/rdf.ttl` |
| RDF 1.1 Semantics | W3C Recommendation 25 February 2014 | https://www.w3.org/TR/rdf11-mt/ | `.../src/rdf11-mt.html` (text: `rdf11-mt.txt`), Sections 8, 9 only |
| RDF 1.1 errata | wiki page | https://www.w3.org/2014/rdf1.1-errata (linked from the Recommendation) | `.../src/errata2.html` (text: `errata2.txt`) |

`$DATA` = `<scratch-root>`. The errata page lists two items for Schema: #15 "Markup & display bug" (editorial, not modelled) and #31 "Inconsistent description of the domain of rdf:property" (both "Fixed in 1.2"). Erratum 31 links to `#ch_predicate` and is the 5.3.3 sentence "P is an instance of rdf:Property" (O1, review NRDFM-1); it is modelled by `S5_3_3_predicate_not_Property_entailed` (countermodel). RDF 1.2 Schema reads "P is an instance of rdfs:Resource". The URL https://www.w3.org/2001/sw/RDFCore/Schema/errata returned 404.

Lean files (namespace `Owl2Verify.SemWeb.Full.RdfSchema`): `Owl2Verify/SemWeb/Full/RdfSchema.lean` (umbrella) and `RdfSchema/{Vocab,Docs,Closure,Semantics,Graphs,Compare,CompareClosed,CompareDoc,CompareMt,Claims,Completion}.lean`. Only `Owl2Verify/SemWeb/RdfSemantics.lean` (earlier fragment, not edited) is imported; no module under `Full/` is imported. Earlier fragment report: `audit/semweb/rdf-semantics.md`; the earlier full translation `coverage/rdf-semantics.md` was read, not imported.

## Summary

109 items in the inventory (rows below): 93 full, 3 simplified, 3 parameter, 0 omitted, 10 informative. The informative rows are informal or non-normative prose with no formal content (Section 4, container intent, the "hen house" analogy, "human readable", "no meaning on its own", "does not define a top property"); the 3 simplified rows are informal words inside formal statements ("has one item", "empty", value spaces of abstract datatypes); the 3 parameter rows delegate to other documents (see their notes).

Lean: 2,553 lines in 12 files (umbrella `RdfSchema.lean` plus 11 parts), 146 theorems (39 decidable checks proved by `decide +kernel` over the vocabulary, documents and tables, 45 prose entailments in `Claims.lean`, 26 in `Semantics.lean` for the bridge, rule soundness and axioms, 2 in `Vocab.lean`, 33 in `Completion.lean`: countermodels, consistency checks, n-ary statements, rules rdfs4a/4b), one second RDFS interpretation `cmModel`, no `example`, no `sorry`, no `axiom`, no `native_decide`. Every file compiles with zero errors. The entailment, countermodel and soundness theorems depend only on `propext`, `Classical.choice`, `Quot.sound`; the `decide +kernel` checks depend on no axiom or on `propext` only.

The three most important limits, in plain words:
1. RDF Schema 1.1 has no semantics of its own. The model theory is the RDFS interpretation structure of the earlier fragment of RDF 1.1 Semantics (datatypes are abstract elements, language tags are lower-cased strings), imported, not re-derived.
2. The rule engine (all of rdfs1-rdfs13, rdfs1 only for rdf:langString) is proved sound, not complete; graph comparisons by the engine are exact difference lists of derivable triples. Non-entailment is proved by countermodel only for the three statements that matter (5.3.3 `rdf:Property`, the 5.2 Note, 2.6/2.7 `rdfs:Datatype` instances); for the subclass-of-rdfs:Literal part of 2.6/2.7 it is still non-derivability.
3. Everything about the infinite family `rdf:_n` is proved for all n >= 1 only for the semantic statements; the graph comparisons instantiate n = 1, 2. The graphs are ground (literals are arbitrary nodes); blank nodes appear only in the 5.2 Note countermodel, stated over the fragment's own triples.

## Coverage table

Status: full, simplified, parameter, omitted. "Sem" = RDFS interpretation of RDF 1.1 Semantics Section 9 taken from the fragment (`RdfsInterpS`, datatypes abstract), a parameter in the sense that RDF Schema 1.1 delegates its semantics to RDF 1.1 Semantics ("Where there is disagreement between this document and the RDF Semantics specification, the RDF Semantics specification should be taken to be correct", Section 1).

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | rdfs: namespace IRI | `rdfsNS` | full | |
| 1 | rdf: namespace IRI | `rdfNS` | full | |
| 1 | "prefix:suffix ... IRI associated with the prefix concatenated with the suffix" | `expand`, `expand_examples`, `N.iri`, `N.ofIri`, `ofIri_iri_rdf`, `ofIri_iri_rdfs`, `iris_nodup` | full | only the two prefixes; the 37 named IRIs are pairwise distinct |
| 1 | Example: "define the eg:author property to have a domain of eg:Document and a range of eg:Person" | `S1_author_example` | full | added in the completion pass |
| 1 | RDF Semantics prevails over this document | `Entails`, `entails_iff`, `Semantics.lean` | parameter | semantics imported from the fragment `RdfSemantics` (`RdfsInterpS`) |
| 2 | "Classes are themselves resources" | `S2_classes_are_resources` | full | added in the completion pass |
| 2, 3 | "If a class C' is a super-class of a class C, then all instances of C are also instances of C'"; same for super-property | `S2_3_superclass_superproperty` | full | added; same triples as the subclass/subproperty readings |
| 2 | "class extension", classes are resources | (model theory: `ICEXT` = `IEXT type`) | parameter | in Sem |
| 2 | "Two classes may have the same set of instances but be different classes" | `S2_classes_same_extension_differ` | full | model built from the fragment's `rdfsModel` |
| 2 | "A class may be a member of its own class extension and may be an instance of itself" | `S2_2_Class_is_Class` | full | |
| 2 | "If a class C is a subclass of C', all instances of C are instances of C'" | `S2_subclass_instances` | full | |
| 2 | "All datatypes are classes. The instances of a class that is a datatype are the members of the value space" | `S2_4_datatype_instances` (classes part) | simplified | value space part is Sem's `vs_str`, `vs_lang`; datatypes abstract |
| 2.1 | rdfs:Resource: "All things described by RDF ... are instances of rdfs:Resource" | `S2_1_things_are_resources` | full | for subjects and objects of true triples |
| 2.1 | "All other classes are subclasses of this class" | `S2_1_classes_sub_Resource` | full | |
| 2.1 | "rdfs:Resource is an instance of rdfs:Class." | `S2_1_Resource_is_Class`, specStmts 2.1 | full | |
| 2.2 | "rdfs:Class is an instance of rdfs:Class." | `S2_2_Class_is_Class`, specStmts 2.2 | full | |
| 2.3 | rdfs:Literal instance of Class, subclass of Resource | `S2_3_Literal`, specStmts 2.3 | full | |
| 2.4 | Datatype both instance and subclass of Class | `S2_4_Datatype`, specStmts 2.4 | full | |
| 2.4 | "Each instance of rdfs:Datatype is a subclass of rdfs:Literal" | `S2_4_datatype_instances` | full | |
| 2.4 | "All instances of rdfs:Datatype correspond to the RDF model of a datatype" | `DatatypesCorrespond`, `datatypesCorrespond_langString` | parameter | every node typed rdfs:Datatype satisfies the argument `isRdfDatatype`, which stands for RDF Concepts |
| 2.5 | rdf:langString instance of Datatype, subclass of Literal | `S2_5_langString`, specStmts 2.5 | full | for D = {langString, xsd:string} |
| 2.6 | rdf:HTML instance of Datatype, subclass of Literal (non-normative) | specStmts 2.6, `S2_6_7_HTML_XMLLiteral_not_derived`, `S2_6_7_HTML_XMLLiteral_not_entailed` | full | statement transcribed; instance part not RDFS-valid (countermodel `cmModel`), subclass part not derivable (see O3) |
| 2.7 | rdf:XMLLiteral instance of Datatype, subclass of Literal (non-normative) | specStmts 2.7, `S2_6_7_HTML_XMLLiteral_not_derived`, `S2_6_7_HTML_XMLLiteral_not_entailed` | full | as 2.6 |
| 2.8 | rdf:Property instance of rdfs:Class | `S2_8_Property_is_Class`, specStmts 2.8 | full | |
| 3 | subproperty: "all pairs of resources related by P are also related by P'" | `S3_subproperty_pairs` | full | |
| 3 | "This specification does not define a top property" | none | informative | a negative statement ("does not define a top property"); no requirement |
| 3 | Note: domain/range give no class-local restrictions | none | informative | informal |
| 3.1 | rdfs:range is an instance of rdf:Property | specStmts 3.1, `S3_1_range_vocabulary` | full | |
| 3.1 | "P rdfs:range C" states P is a Property, C a Class | `S3_1_range_typing` | full | |
| 3.1 | objects of P-triples are instances of C | `S3_1_range_values` | full | |
| 3.1 | several rdfs:range values: instances of all the classes | `S3_1_several_ranges`, `S3_1_all_ranges` | full | any finite list of ranges |
| 3.1 | range of rdfs:range is Class | `S3_1_range_vocabulary`, specStmts 3.1 | full | |
| 3.1 | domain of rdfs:range is Property | `S3_1_range_vocabulary`, specStmts 3.1 | full | |
| 3.2 | rdfs:domain instance of Property | specStmts 3.2 | full | |
| 3.2 | "P rdfs:domain C" states P Property, C Class | `S3_2_domain_typing` | full | |
| 3.2 | subjects of P-triples are instances of C | `S3_2_domain_values` | full | |
| 3.2 | several rdfs:domain values: instances of all | `S3_2_several_domains`, `S3_2_all_domains` | full | any finite list of domains | |
| 3.2 | domain of rdfs:domain is Property; range of rdfs:domain is Class | `S3_2_domain_vocabulary`, specStmts 3.2 | full | |
| 3.3 | rdf:type instance of Property | specStmts 3.3 | full | |
| 3.3 | "R rdf:type C" states C instance of Class, R instance of C | `S3_3_type` | full | |
| 3.3 | domain Resource, range Class | `S3_3_type`, specStmts 3.3 | full | |
| 3.4 | rdfs:subClassOf instance of Property | specStmts 3.4 | full | |
| 3.4 | "C1 rdfs:subClassOf C2" states both are Classes | `S3_4_subClassOf_typing` | full | |
| 3.4 | "The rdfs:subClassOf property is transitive" | `S3_4_subClassOf_transitive` | full | |
| 3.4 | domain and range Class | specStmts 3.4, `S3_4_subClassOf_typing` | full | |
| 3.5 | rdfs:subPropertyOf instance of Property | specStmts 3.5 | full | |
| 3.5 | "P1 rdfs:subPropertyOf P2" states both are Properties | `S3_5_subPropertyOf_typing` | full | |
| 3.5 | "The rdfs:subPropertyOf property is transitive" | `S3_5_subPropertyOf_transitive` | full | |
| 3.5 | domain and range Property | specStmts 3.5, `S3_5_subPropertyOf_typing` | full | |
| 3.6 | rdfs:label instance of Property, domain Resource, range Literal | specStmts 3.6, `S3_6_label` | full | |
| 3.6 | "L is a human readable label for R"; multilingual labels | none | informative | informal |
| 3.7 | rdfs:comment instance of Property, domain Resource, range Literal | specStmts 3.7, `S3_7_comment` | full | |
| 3.7 | "L is a human readable description of R" | none | informative | informal |
| 4 | Using domain and range (non-normative) | none | informative | section is marked non-normative and says the specification "does not say whether or how an application should use it" |
| 5.1 | containers: Bag/Seq/Alt informal intent ("intended to be unordered" etc.) | none | informative | informal, non-normative |
| 5.1 | "The same resource may appear in a container more than once ... a container may be contained in itself" | `S5_1_container_repeat_and_self` | full | added: RDFS-consistency in the fragment's `rdfsModel` |
| 5.1 | "a property of a container is not necessarily a property of all of its members" (hen house) | none | informative | informal analogy; a non-entailment would need a model with a partial user property, not built |
| 5.1 | Bag, Seq, Alt "formally no different" | `container_classes_symmetric` | full | renaming symmetry of the three graphs; the model-theoretic symmetry is not proved |
| 5.1.1 | rdfs:Container superclass of Bag, Seq, Alt | specStmts 5.1.1, `S5_1_containers` | full | Container being an instance of Class is from Table 6.1 and the namespace document, not the 5.1.1 sentence |
| 5.1.2-5.1.4 | Bag, Seq, Alt subclass of Container | specStmts 5.1.2-4, `S5_1_containers` | full | |
| 5.1.4 | "The first member ... rdf:_1 ... is the default choice" | none | informative | informal |
| 5.1.5 | CMP has instances rdf:_1, rdf:_2 ... | `S5_1_5_cmp_instance` | full | n ≥ 1, for every n |
| 5.1.5 | CMP subclass of rdf:Property | specStmts 5.1.5, `S5_1_5_CMP_sub_Property` | full | |
| 5.1.5 | "Each instance of CMP is an rdfs:subPropertyOf the rdfs:member property" | `S5_1_5_cmp_instance` | full | for the rdf:_n (the Sem condition `cmp_sub` covers all instances) |
| 5.1.5 | "rdf:_nnn where nnn is the decimal representation of an integer greater than 0 with no leading zeros" | `parseCmpSuffix`, `N.ofIri`, `cmp_roundtrip`, `cmp_not_zero`, `cmp_no_leading_zero`, `cmp_not_digits`, `cmp_big` | full | checked for n ≤ 12 and four boundary cases |
| 5.1.5 | "C rdf:_nnn O states that O is a member of the container C" | `S5_1_5_member` | full | |
| 5.1.5 | "Container membership properties may be applied to resources other than containers" | `S5_1_5_member` (no condition on C) | full | |
| 5.1.6 | rdfs:member instance of Property, domain/range Resource | specStmts 5.1.6, `S5_1_6_member` | full | |
| 5.1.6 | "each container membership property has an rdfs:subPropertyOf relationship to rdfs:member" | `S5_1_5_cmp_instance`, `S5_1_5_member` | full | |
| 5.2 | Note: "RDFS does not require that there be only one first element ..., or even that a list-like structure have a first element" | `S5_2_note_first_not_required`, `S5_2_4_rest_nil_no_first_entailed`, `S5_2_note_several_first`, `S5_2_4_rest_nil_no_first` | full | countermodel: `L rdf:rest rdf:nil` does not entail `L rdf:first _:b`; two first elements are RDFS-consistent |
| 5.2.1 | rdf:List instance of rdfs:Class | specStmts 5.2.1 | full | |
| 5.2.2 | rdf:first instance of Property, domain List, range Resource | specStmts 5.2.2, `S5_2_lists` | full | |
| 5.2.3 | rdf:rest instance of Property, domain List, range List | specStmts 5.2.3, `S5_2_lists` | full | |
| 5.2.4 | rdf:nil instance of rdf:List | specStmts 5.2.4, `S5_2_lists` | full | |
| 5.2.4 | "L rdf:rest rdf:nil states that L is an instance of rdf:List that has one item" | `S5_2_lists` (instance part), `S5_2_4_rest_nil_no_first_entailed` | simplified | "has one item" is informal intent, not an RDFS condition (review NRDFM-2); the countermodel shows no first item is entailed |
| 5.3.1 | rdf:Statement instance of Class; "in the domain of" subject, predicate, object | specStmts 5.3.1, 5.3.2-4 | full | |
| 5.3.1 | subject/predicate/object of a statement are instances of Resource / Property / Resource | `S5_3_reification`, `S5_3_3_predicate_not_Property_entailed` | full | Resource parts entailed; the Property part is not entailed (countermodel, O1, RDF 1.1 erratum 31) |
| 5.3.1 | "Different individual rdf:Statement instances may have the same values" | `S5_3_1_same_values` | full | RDFS-consistency of two distinct statements with the same values (`rdfsModel`) |
| 5.3.2 | rdf:subject instance of Property, domain Statement, range Resource; "S rdf:subject R states S is an rdf:Statement" | specStmts 5.3.2, `S5_3_reification` | full | |
| 5.3.3 | rdf:predicate: same; "that P is an instance of rdf:Property" | specStmts 5.3.3, `S5_3_reification`, `S5_3_3_predicate_not_Property`, `S5_3_3_predicate_not_Property_entailed`, `S5_3_3_predicate_not_Property_allRules` | full | clause transcribed and proved NOT entailed (countermodel `cmModel`; O1, RDF 1.1 erratum 31, fixed in RDF 1.2) |
| 5.3.4 | rdf:object | specStmts 5.3.4, `S5_3_reification` | full | |
| 5.4.1 | rdfs:seeAlso instance of Property, domain/range Resource | specStmts 5.4.1, `S5_4_utility` | full | |
| 5.4.1 | "O may provide additional information about S ... not required to be retrievable" | none | informative | informal |
| 5.4.2 | rdfs:isDefinedBy instance of Property, domain/range Resource | specStmts 5.4.2, `S5_4_utility` | full | |
| 5.4.2 | "rdfs:isDefinedBy is a subproperty of rdfs:seeAlso" | specStmts 5.4.2, `S5_4_2_isDefinedBy` | full | |
| 5.4.3 | rdf:value instance of Property, domain/range Resource | specStmts 5.4.3, `S5_4_utility` | full | |
| 5.4.3 | "rdf:value has no meaning on its own" | none | informative | "rdf:value has no meaning on its own": a statement without a condition |
| 5.4.3 | Example 1 (weight with rdf:value 2.4, units) | `example1_resources` | full | blank node replaced by an IRI, literal as an arbitrary node |
| 6.1 | Table "RDF classes", 15 rows (name, comment) | `tab61`, `tab61Triples` | full | |
| 6.1 | each row is a class: prose vs table | `tab61_vs_prose` | full | table adds the three datatypes as classes |
| 6.1 | row comments vs namespace-document comments | `comments_vs_doc`, `comments_agree_count` | full | 4 of 15 comments differ (O4) |
| 6.2 | Table "RDF properties", 16 rows (name, comment, domain, range) | `tab62`, `tab62Triples` | full | |
| 6.2 | table rows = prose domains and ranges (both directions) | `tab62_eq_prose` | full | |
| 6.2 | row comments = namespace-document comments | `comments_vs_doc` | full | all 16 agree |
| 6 | closing paragraph: rdf:_1, rdf:_2 ... each sub-property of rdfs:member and instance of CMP | `specCmpStmt`, `S5_1_5_cmp_instance` | full | |
| 6 | "an instance of rdf:List called rdf:nil that is an empty rdf:List" | specStmts 5.2.4 | simplified | "empty" is not formal |
| ns docs | rdfs: document, 87 triples, in file order | `docRdfs`, `docRdfs_length` | full | externally diffed against the saved Turtle: 87 = 87, same order |
| ns docs | rdf: document, 127 triples | `docRdf`, `docRdf_length` | full | 127 = 127, same order |
| ns docs | every term has rdfs:label = local name and rdfs:isDefinedBy its document | `doc_labels_defined` | full | |
| ns docs | document vs prose and tables, literal | `spec_vs_doc_explicit` | full | exact difference lists (O5, O6) |
| ns docs | document vs prose and tables, up to RDFS inference | `spec_in_doc_closure`, `doc_vs_spec_closure`, `cmp_not_in_doc` | full | exact difference lists |
| ns docs | integrity: domain/range/subClassOf/subPropertyOf/type typing | `wellTyped`, `wellTyped_all` | full | |
| ns docs | no property has two domains/ranges | `single_domain_range` | full | |
| RDF 1.1 Semantics 8 | RDF axiomatic triples (8 finite + rdf:_n family) | `mtRdfAx`, `mtRdfCmp` | full | family instantiated for n = 1, 2 |
| RDF 1.1 Semantics 9 | RDFS axiomatic triples (38 finite + 3 per rdf:_n) | `mtRdfsAx`, `mtRdfsCmp` | full | agrees entry for entry with the fragment's `rdfsAxV` (`mtAxioms_sat`) |
| RDF 1.1 Semantics 9 | "Some rdfs-valid triples" (23 rows) | `mtValid`, `mt_valid_vs`, `mt_valid_vs_tables`, `mtValid_21` | full | 21 proved valid, 2 not derivable (O3, known) |
| RDF 1.1 Semantics 9 | axiomatic triples vs document | `mt_axioms_in_docs`, `mt_cmp_extra`, `doc_vs_mt_closure`, `spec_vs_mt_closure` | full | exact difference lists |
| RDF 1.1 Semantics 9 | RDFS rules rdfs1-13 as engine | `derive`, `closure`, `isClosed`, `derive_sound`, `closure_sound`; `rule4`, `deriveR`, `closureR`, `isClosedR`, `deriveR_sound`, `closureR_sound` | full | rdfs1 = `mtDatatypeCond` (rdf:langString; xsd:string is outside the vocabulary of this module); rdfs4a/4b added in `rule4`; fuel 3 rounds, results certified closed (`isClosed`, `isClosedR`); soundness proved, completeness not claimed |
| RDF 1.1 Semantics 9 | each RDFS condition used by the engine | `r2`..`r13` | full | one lemma per rule from `RdfsInterpS` fields |

## Validation

- Section 1: `expand_examples` (rdf:type, rdfs:Class, unknown prefix); 37 IRIs distinct (`iris_nodup`); IRI to term and back (`ofIri_iri_rdf`, `ofIri_iri_rdfs`).
- Section 5.1.5 syntax: `cmp_roundtrip` (n = 1..12), `cmp_not_zero`, `cmp_no_leading_zero`, `cmp_not_digits`, `cmp_big`.
- Namespace documents: transcription checked by an external script against the saved Turtle (87 and 127 triples, same set, same order); `docRdfs_length`, `docRdf_length`. Label, comment, isDefinedBy: `doc_labels_defined`, `comments_vs_doc`.
- Tables of Section 6, row by row: `tab62_eq_prose`, `tab61_vs_prose`, `comments_vs_doc`; Table 6.2 domains and ranges equal the prose in both directions.
- Prose against documents: `spec_vs_doc_explicit`, `spec_in_doc_closure`, `doc_vs_spec_closure`, `cmp_not_in_doc`, each an exact difference list.
- Prose and documents against the axiomatic triples of RDF 1.1 Semantics: `mt_axioms_in_docs` (all 46 finite axiomatic triples are literally in the namespace documents and in the prose and tables), `mt_cmp_extra`, `doc_vs_mt_closure`, `spec_vs_mt_closure`, `mt_valid_vs`, `mt_valid_vs_tables`, `mtAxioms_sat` (the transcribed axiomatic triples are true in every RDFS interpretation of the fragment; they equal the fragment's own `rdfAxV`, `rdfsAxV` entry for entry).
- The engine: `derive_sound`, `closure_sound` (every rule is sound for every RDFS interpretation); `clAx_eq`, `clSpec_eq`, `clDoc_eq` (stored closures equal computed ones); `clAx_closed`, `clSpec_closed`, `clDoc_closed`.
- Prose statements as entailments: all of `Claims.lean`, one theorem per statement (see table). Document Example 1: `example1_resources`.
- Integrity: `wellTyped_all` (every domain, range, subClassOf, subPropertyOf, type triple of the three graphs is typed as Sections 3.1-3.5 say); `single_domain_range`; `container_classes_symmetric`.
- Completion pass: a second RDFS interpretation `cmModel` (every field of `RdfsInterpS` proved) gives the countermodels `S5_3_3_predicate_not_Property_entailed`, `S5_2_note_first_not_required` (blank-node form, over the fragment's triples), `S5_2_4_rest_nil_no_first_entailed`, `S2_6_7_HTML_XMLLiteral_not_entailed`; `cm_predicate_premise_statement` checks the countermodel is not vacuous. Permissions as consistency in `rdfsModel`: `S5_1_container_repeat_and_self`, `S5_2_note_several_first`, `S5_3_1_same_values`. Introduction example: `S1_author_example`. Rules 4a/4b: `rule4_example`, and the all-rules closure check `S5_3_3_predicate_not_Property_allRules` (agrees with the countermodel).
- Earlier fragment: `Owl2Verify/SemWeb/RdfSemantics.lean` is imported and reused (its `RdfsInterpS`, `rdfsModel`). Its headline findings (RS-1..RS-5) concern Appendix A of RDF 1.1 Semantics, not RDF Schema; they are not re-stated here. The full model reproduces the fragment's axiomatic triples exactly (`mtAxioms_sat`).

## Stated claims not proved

- 5.1.2-5.1.4 "Whilst formally it is no different": proved as renaming symmetry of three graphs (`container_classes_symmetric`), not as invariance of RDFS entailment under permuting the three classes.
- 2 "Associated with each class is a set, the class extension": the model theory object, taken from the fragment, not re-derived.
- 2.6, 2.7: the non-entailment of the `rdfs:subClassOf rdfs:Literal` part for `rdf:HTML`/`rdf:XMLLiteral` is shown only as non-derivability (the instance-of-rdfs:Datatype part has a countermodel; the earlier full translation of RDF 1.1 Semantics proves the Class rows invalid, O6 there).
- Completeness of the rule engine for ground RDFS entailment on schema triples is not claimed or proved.

## Observations

- O1 (5.3.3, possible specification defect, new): "S rdf:predicate P states that S is an instance of rdf:Statement, that P is an instance of rdf:Property and that the predicate of S is P." The stated range of rdf:predicate is `rdfs:Resource` ("The rdfs:domain of rdf:predicate is rdf:Statement and the rdfs:range is rdfs:Resource", also Table 6.2, the namespace document and RDF 1.1 Semantics), so `P rdf:type rdf:Property` does not follow; the rules derive it for none of the graphs (`S5_3_3_predicate_not_Property`). Choice: transcribed both sentences; only the range statement is entailed (`S5_3_reification`). Not in the earlier audit (no mention in `audit/semweb`). Probably a prose slip from RDF 1.0, since the same wording is in the 2004 text. The completion pass builds a countermodel (`S5_3_3_predicate_not_Property_entailed`), so the clause is proved not entailed. It is RDF 1.1 erratum 31 (linked to `#ch_predicate`), fixed in RDF 1.2 Schema ("P is an instance of rdfs:Resource"), so not new. Review (2nd round): KNOWN, NRDFM-1.
- O2 (5.2.4 and Note in 5.2): "states that L is an instance of rdf:List that has one item; that item can be indicated using the rdf:first property" against "RDFS does not require ... that a list-like structure have a first element". Choice: only the instance part is formal (`S5_2_lists`); no rdf:first triple is derived (`S5_2_4_rest_nil_no_first`). Not in the earlier audit; not a defect (the first sentence is informal). The completion pass proves the Note by countermodel (`S5_2_note_first_not_required`). Review (2nd round): refuted, NRDFM-2. Review: refuted, the "one item" sentence is informal prose in a non-normative section; the Note restricts entailment only.
- O3 (2.6, 2.7, Section 9 of RDF 1.1 Semantics): the document says rdf:HTML and rdf:XMLLiteral are instances of rdfs:Datatype and subclasses of rdfs:Literal (marked non-normative) and the namespace document says the same; RDF 1.1 Semantics lets RDF interpretations "fail to recognize" them, and its list of "rdfs-valid triples" has `rdf:XMLLiteral rdf:type rdfs:Class` and `rdf:HTML rdf:type rdfs:Class`. The rule engine does not derive them from the axiomatic triples (`doc_vs_mt_closure`, `mt_valid_vs`, `S2_6_7_HTML_XMLLiteral_not_derived`). Choice: statements transcribed with the normative flag false. Already in the earlier audit (coverage/rdf-semantics.md, O6; counter-proved there). The completion pass adds the countermodel for the instance part here (`S2_6_7_HTML_XMLLiteral_not_entailed`). Review (2nd round): ALREADY AUDITED, NRDFM-3 (newdefects/rdf-core.md NRDF-1).
- O4 (Table 6.1 against the rdf: and rdfs: namespace documents): four of the fifteen comments differ: Literal ("e.g." in the table, "eg." in the document), rdf:langString, rdf:HTML, rdf:XMLLiteral (table "The class of ... literal values", document "The datatype of ..."). The 16 comments of Table 6.2 agree exactly (`comments_vs_doc`). Choice: both transcribed; no semantic effect. New. Review (2nd round): CONFIRMED-NARROW (editorial, no effect), NRDFM-4.
- O5 (Table 6.1 against Sections 2.5-2.7): the table lists rdf:langString, rdf:HTML, rdf:XMLLiteral as classes; the prose calls them instances of rdfs:Datatype; "rdfs:Datatype ... subclass of rdfs:Class" makes them classes, so the table rows follow (`tab61_in_prose_closure`). The namespace documents likewise never state `rdf:type rdfs:Class` for them. Choice: both forms kept (`tab61_vs_prose`). New, editorial. Review (2nd round): refuted, NRDFM-5. Review: refuted, the table rows follow from rdfs:Datatype rdfs:subClassOf rdfs:Class; nothing is inconsistent.
- O6 (namespace documents against the prose): the rdf: document has five terms not in RDF Schema 1.1: rdf:PlainLiteral, rdf:JSON, rdf:CompoundLiteral, rdf:language, rdf:direction (the last two have a domain and no range); it has no rdf:_n. RDF 1.1 Semantics adds `rdf:_n rdfs:domain rdfs:Resource` and `rdfs:range rdfs:Resource` for every n, which neither RDF Schema 1.1 nor the namespace documents state (`mt_cmp_extra`, `cmp_not_in_doc`). Choice: exact difference lists proved. New. Review (2nd round): CONFIRMED-NARROW, NRDFM-6 (the namespace document now serves the RDF 1.2 vocabulary, so differences from the 2014 text are expected; no behaviour).
- O7 (normative status): "5.1 Container Classes and Properties This section is non-normative", likewise 5.2, 5.3, 2.6, 2.7, 4, 6. The sentences that give the domain and range of rdf:first, rdf:rest, rdf:subject, rdf:predicate, rdf:object and the sub-property relation of container membership properties therefore sit in non-normative sections of RDF Schema 1.1; they are normative only through the axiomatic triples of RDF 1.1 Semantics. Choice: `Stmt.normative` flag records the status of the enclosing section. New, editorial. Review (2nd round): CONFIRMED-NARROW (editorial), NRDFM-7; same layout in RDF 1.2 Schema.
- O8 (5.1.1): "The rdfs:Container class is a super-class of the RDF Container classes" does not state that rdfs:Container is an instance of rdfs:Class; Table 6.1 and the namespace document do. Choice: instance statement included in the 5.1.1 row, derivable (`mt_valid_vs`). New, editorial. Review (2nd round): refuted, NRDFM-8. Review: refuted, Table 6.1 and the namespace document state it; RDF Schema is not an exhaustive axiomatisation.
- O9 (3.4, 3.5): "The rdfs:subClassOf property is transitive" and the same for rdfs:subPropertyOf; RDF 1.1 Semantics also makes both reflexive on classes/properties, which Schema does not say. Choice: only transitivity stated as a theorem (`S3_4_subClassOf_transitive`); reflexivity is the engine rules rdfs6 and rdfs10. New, editorial. Review (2nd round): refuted, NRDFM-9. Review: refuted, reflexivity belongs to RDF Semantics (rdfs6, rdfs10), which the Introduction makes authoritative.
- O10 (errata): the errata page lists #15 (markup, Schema) and #31 ("Inconsistent description of the domain of rdf:property", Schema), both editorial and fixed in RDF 1.2; the page gives no text of the proposed change, so it could not be compared. The statement in 3.1-3.2 "The rdfs:domain of rdfs:range is the class rdf:Property" agrees with the namespace document and Table 6.2. Not modelled. Correction (completion pass): the errata HTML links erratum 31 to `#ch_predicate`, so it is the 5.3.3 item of O1, now modelled by the countermodel; erratum 15 is markup only. Review (2nd round): refuted, NRDFM-10. Review: refuted, erratum 31 is about rdf:predicate (O1), not about 3.1-3.2.

## Completion pass (December 2026)

Corrections from the review (audit/semweb/newdefects/rdf-more.md, NRDFM-1 to NRDFM-10):
- O1 / NRDFM-1 (KNOWN): the observation called the 5.3.3 clause new; it is RDF 1.1 erratum 31, fixed in RDF 1.2 Schema. Text corrected, and the "not derived" result is now a proof of non-entailment (`S5_3_3_predicate_not_Property_entailed`, countermodel `cmModel`). The doc comment of `S5_3_3_predicate_not_Property` names the erratum.
- O10 / NRDFM-10 (refuted): the Documents paragraph said erratum 31 does not change a triple and is not modelled; corrected: erratum 31 is the 5.3.3 item.
- O2, O5, O8, O9 (refuted): "Review: refuted, ..." added. No Lean theorem calls them defects; the doc comment of `S5_2_4_rest_nil_no_first` now says "has one item" is informal intent, not a defect.
- O3 (already audited), O4, O6, O7 (confirmed, editorial): review verdicts added; no Lean change needed.

Rows moved to full:
- 5.2 Note (was simplified): countermodel in blank-node form and consistency of two first elements.
- 5.3.1 subject/predicate/object typing and 5.3.3 rdf:predicate (were simplified): countermodel for the rdf:Property clause.
- RDF 1.1 Semantics rule engine (was simplified): rules rdfs4a/4b added (`rule4`, `deriveR`, `closureR`, soundness `closureR_sound`); rdfs1 is `mtDatatypeCond`.
- 5.3.1 "Different individual rdf:Statement instances may have the same values" (was omitted): consistency check `S5_3_1_same_values`.
- 3.1, 3.2 several ranges/domains: now any finite list (`S3_1_all_ranges`, `S3_2_all_domains`), removed from "Stated claims not proved".
- 2.6, 2.7: instance-of-rdfs:Datatype part now has a countermodel (`S2_6_7_HTML_XMLLiteral_not_entailed`).

Rows added (re-inventory): Section 1 eg:author example; Section 2 "Classes are themselves resources"; Sections 2-3 super-class and super-property readings; Section 5.1 "may appear more than once / contained in itself" (split from the informal container row, full); Section 5.1 hen-house sentence (omitted, informal analogy).

New Lean file `RdfSchema/Completion.lean` (imported by the umbrella); `Claims.lean` doc comments edited; no declaration renamed or deleted.

Still simplified or omitted, with reasons:
- simplified: 2 value spaces of datatypes (datatypes are abstract in the imported model theory; value spaces belong to RDF Concepts / XSD); 5.2.4 "has one item" and 6 "empty rdf:List" (informal words, no RDFS condition).
- omitted: 2.4 RDF Concepts datatype model, 3 "no top property", 3 Note on class-local restrictions, 3.6/3.7 "human readable", Section 4, 5.1 container intent, 5.1 hen-house analogy, 5.1.4 "default choice", 5.4.1 retrievability, 5.4.3 "no meaning on its own": informal prose without formal content (the hen-house sentence could be a non-entailment, but needs a model with a partial user property; not built).
- parameter: RDF Semantics as the model theory (imported fragment), class extensions.

New observations: none.
