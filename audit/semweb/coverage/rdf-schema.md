# RDF Schema 1.1: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| RDF Schema 1.1 | W3C Recommendation 25 February 2014 (status update 1 Dec 2023) | https://www.w3.org/TR/rdf-schema/ | `$DATA/semweb-audit-scratch/full/rdf-schema/src/rdf-schema.html` (text: `rdf-schema.txt`) |
| Namespace document rdfs: | served as Turtle (content negotiation), fetched 11 Dec 2026 | http://www.w3.org/2000/01/rdf-schema | `.../src/rdfs.ttl` |
| Namespace document rdf: | served as Turtle, `dc:date "2019-12-16"`, fetched 11 Dec 2026 | http://www.w3.org/1999/02/22-rdf-syntax-ns | `.../src/rdf.ttl` |
| RDF 1.1 Semantics | W3C Recommendation 25 February 2014 | https://www.w3.org/TR/rdf11-mt/ | `.../src/rdf11-mt.html` (text: `rdf11-mt.txt`), Sections 8, 9 only |
| RDF 1.1 errata | wiki page | https://www.w3.org/2014/rdf1.1-errata (linked from the Recommendation) | `.../src/errata2.html` (text: `errata2.txt`) |

`$DATA` = `<scratch-root>`. The errata page lists two items for Schema, both editorial: #15 "Markup & display bug" and #31 "Inconsistent description of the domain of rdf:property" (both "Fixed in 1.2"); neither changes a triple, and the page gives no more detail, so neither is modelled. The URL https://www.w3.org/2001/sw/RDFCore/Schema/errata returned 404.

Lean files (namespace `Owl2Verify.SemWeb.Full.RdfSchema`): `Owl2Verify/SemWeb/Full/RdfSchema.lean` (umbrella) and `RdfSchema/{Vocab,Docs,Closure,Semantics,Graphs,Compare,CompareClosed,CompareDoc,CompareMt,Claims}.lean`. Only `Owl2Verify/SemWeb/RdfSemantics.lean` (earlier fragment, not edited) is imported; no module under `Full/` is imported. Earlier fragment report: `audit/semweb/rdf-semantics.md`; the earlier full translation `coverage/rdf-semantics.md` was read, not imported.

## Summary

104 items in the inventory (rows below): 84 full, 7 simplified, 2 parameter, 11 omitted. The 11 omitted rows are informal or non-normative prose with no formal content (Section 4, container intent, "human readable", "no meaning on its own", "does not define a top property").

Lean: 2,045 lines in 11 files (umbrella `RdfSchema.lean` plus 10 parts), 112 theorems (39 decidable checks proved by `decide +kernel` over the vocabulary, documents and tables, 45 prose entailments in `Claims.lean`, 26 in `Semantics.lean` for the bridge, rule soundness and axioms, 2 in `Vocab.lean`), no `example`, no `sorry`, no `axiom`, no `native_decide`. Every file compiles with zero errors. The entailment and soundness theorems depend only on `propext`, `Classical.choice`, `Quot.sound`; the `decide +kernel` checks depend on no axiom.

The three most important limits, in plain words:
1. RDF Schema 1.1 has no semantics of its own. The model theory is the RDFS interpretation structure of the earlier fragment of RDF 1.1 Semantics (datatypes are abstract elements, language tags are lower-cased strings), imported, not re-derived.
2. "Not derivable" statements (rdf:HTML and rdf:XMLLiteral as datatypes, `rdf:predicate` giving `rdf:Property`, `rdf:rest rdf:nil` giving `rdf:first`) are results about a ground rule engine (rdfs2, 3, 5-13; rules 1, 4a, 4b omitted) certified closed on the three graphs, not proofs of non-entailment: no countermodel is built.
3. Everything about the infinite family `rdf:_n` is proved for all n >= 1 only for the semantic statements; the graph comparisons instantiate n = 1, 2. The graphs are ground (no blank nodes, literals are arbitrary nodes).

## Coverage table

Status: full, simplified, parameter, omitted. "Sem" = RDFS interpretation of RDF 1.1 Semantics Section 9 taken from the fragment (`RdfsInterpS`, datatypes abstract), a parameter in the sense that RDF Schema 1.1 delegates its semantics to RDF 1.1 Semantics ("Where there is disagreement between this document and the RDF Semantics specification, the RDF Semantics specification should be taken to be correct", Section 1).

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | rdfs: namespace IRI | `rdfsNS` | full | |
| 1 | rdf: namespace IRI | `rdfNS` | full | |
| 1 | "prefix:suffix ... IRI associated with the prefix concatenated with the suffix" | `expand`, `expand_examples`, `N.iri`, `N.ofIri`, `ofIri_iri_rdf`, `ofIri_iri_rdfs`, `iris_nodup` | full | only the two prefixes; the 37 named IRIs are pairwise distinct |
| 1 | RDF Semantics prevails over this document | `Entails`, `entails_iff`, `Semantics.lean` | parameter | semantics imported from the fragment `RdfSemantics` (`RdfsInterpS`) |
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
| 2.4 | "All instances of rdfs:Datatype correspond to the RDF model of a datatype" | none | omitted | not formal (refers to RDF Concepts) |
| 2.5 | rdf:langString instance of Datatype, subclass of Literal | `S2_5_langString`, specStmts 2.5 | full | for D = {langString, xsd:string} |
| 2.6 | rdf:HTML instance of Datatype, subclass of Literal (non-normative) | specStmts 2.6, `S2_6_7_HTML_XMLLiteral_not_derived` | full | statement transcribed; not derivable from the RDF 1.1 Semantics axioms (see O3) |
| 2.7 | rdf:XMLLiteral instance of Datatype, subclass of Literal (non-normative) | specStmts 2.7, `S2_6_7_HTML_XMLLiteral_not_derived` | full | as 2.6 |
| 2.8 | rdf:Property instance of rdfs:Class | `S2_8_Property_is_Class`, specStmts 2.8 | full | |
| 3 | subproperty: "all pairs of resources related by P are also related by P'" | `S3_subproperty_pairs` | full | |
| 3 | "This specification does not define a top property" | none | omitted | negative statement, no formal content |
| 3 | Note: domain/range give no class-local restrictions | none | omitted | informal |
| 3.1 | rdfs:range is an instance of rdf:Property | specStmts 3.1, `S3_1_range_vocabulary` | full | |
| 3.1 | "P rdfs:range C" states P is a Property, C a Class | `S3_1_range_typing` | full | |
| 3.1 | objects of P-triples are instances of C | `S3_1_range_values` | full | |
| 3.1 | several rdfs:range values: instances of all the classes | `S3_1_several_ranges` | full | for two ranges (induction to n is immediate) |
| 3.1 | range of rdfs:range is Class | `S3_1_range_vocabulary`, specStmts 3.1 | full | |
| 3.1 | domain of rdfs:range is Property | `S3_1_range_vocabulary`, specStmts 3.1 | full | |
| 3.2 | rdfs:domain instance of Property | specStmts 3.2 | full | |
| 3.2 | "P rdfs:domain C" states P Property, C Class | `S3_2_domain_typing` | full | |
| 3.2 | subjects of P-triples are instances of C | `S3_2_domain_values` | full | |
| 3.2 | several rdfs:domain values: instances of all | `S3_2_several_domains` | full | |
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
| 3.6 | "L is a human readable label for R"; multilingual labels | none | omitted | informal |
| 3.7 | rdfs:comment instance of Property, domain Resource, range Literal | specStmts 3.7, `S3_7_comment` | full | |
| 3.7 | "L is a human readable description of R" | none | omitted | informal |
| 4 | Using domain and range (non-normative) | none | omitted | "does not say whether or how an application should use it": no formal content |
| 5.1 | containers: "a container may be contained in itself"; Bag/Seq/Alt informal intent | none | omitted | informal, non-normative |
| 5.1 | Bag, Seq, Alt "formally no different" | `container_classes_symmetric` | full | renaming symmetry of the three graphs; the model-theoretic symmetry is not proved |
| 5.1.1 | rdfs:Container superclass of Bag, Seq, Alt | specStmts 5.1.1, `S5_1_containers` | full | Container being an instance of Class is from Table 6.1 and the namespace document, not the 5.1.1 sentence |
| 5.1.2-5.1.4 | Bag, Seq, Alt subclass of Container | specStmts 5.1.2-4, `S5_1_containers` | full | |
| 5.1.4 | "The first member ... rdf:_1 ... is the default choice" | none | omitted | informal |
| 5.1.5 | CMP has instances rdf:_1, rdf:_2 ... | `S5_1_5_cmp_instance` | full | n ≥ 1, for every n |
| 5.1.5 | CMP subclass of rdf:Property | specStmts 5.1.5, `S5_1_5_CMP_sub_Property` | full | |
| 5.1.5 | "Each instance of CMP is an rdfs:subPropertyOf the rdfs:member property" | `S5_1_5_cmp_instance` | full | for the rdf:_n (the Sem condition `cmp_sub` covers all instances) |
| 5.1.5 | "rdf:_nnn where nnn is the decimal representation of an integer greater than 0 with no leading zeros" | `parseCmpSuffix`, `N.ofIri`, `cmp_roundtrip`, `cmp_not_zero`, `cmp_no_leading_zero`, `cmp_not_digits`, `cmp_big` | full | checked for n ≤ 12 and four boundary cases |
| 5.1.5 | "C rdf:_nnn O states that O is a member of the container C" | `S5_1_5_member` | full | |
| 5.1.5 | "Container membership properties may be applied to resources other than containers" | `S5_1_5_member` (no condition on C) | full | |
| 5.1.6 | rdfs:member instance of Property, domain/range Resource | specStmts 5.1.6, `S5_1_6_member` | full | |
| 5.1.6 | "each container membership property has an rdfs:subPropertyOf relationship to rdfs:member" | `S5_1_5_cmp_instance`, `S5_1_5_member` | full | |
| 5.2 | Note: no requirement of one first element | `S5_2_4_rest_nil_no_first` | simplified | rules derive no rdf:first triple (non-derivability, not a countermodel) |
| 5.2.1 | rdf:List instance of rdfs:Class | specStmts 5.2.1 | full | |
| 5.2.2 | rdf:first instance of Property, domain List, range Resource | specStmts 5.2.2, `S5_2_lists` | full | |
| 5.2.3 | rdf:rest instance of Property, domain List, range List | specStmts 5.2.3, `S5_2_lists` | full | |
| 5.2.4 | rdf:nil instance of rdf:List | specStmts 5.2.4, `S5_2_lists` | full | |
| 5.2.4 | "L rdf:rest rdf:nil states that L is an instance of rdf:List that has one item" | `S5_2_lists` (instance part), `S5_2_4_rest_nil_no_first` | simplified | "has one item" is not formal; rules derive no rdf:first |
| 5.3.1 | rdf:Statement instance of Class; "in the domain of" subject, predicate, object | specStmts 5.3.1, 5.3.2-4 | full | |
| 5.3.1 | subject/predicate/object of a statement are instances of Resource / Property / Resource | `S5_3_reification`, `S5_3_3_predicate_not_Property` | simplified | the Property part does not follow (O1) |
| 5.3.1 | "Different individual rdf:Statement instances may have the same values" | none | omitted | permission, no constraint to check |
| 5.3.2 | rdf:subject instance of Property, domain Statement, range Resource; "S rdf:subject R states S is an rdf:Statement" | specStmts 5.3.2, `S5_3_reification` | full | |
| 5.3.3 | rdf:predicate: same; "that P is an instance of rdf:Property" | specStmts 5.3.3, `S5_3_reification`, `S5_3_3_predicate_not_Property` | simplified | last clause does not follow from the stated range (O1) |
| 5.3.4 | rdf:object | specStmts 5.3.4, `S5_3_reification` | full | |
| 5.4.1 | rdfs:seeAlso instance of Property, domain/range Resource | specStmts 5.4.1, `S5_4_utility` | full | |
| 5.4.1 | "O may provide additional information about S ... not required to be retrievable" | none | omitted | informal |
| 5.4.2 | rdfs:isDefinedBy instance of Property, domain/range Resource | specStmts 5.4.2, `S5_4_utility` | full | |
| 5.4.2 | "rdfs:isDefinedBy is a subproperty of rdfs:seeAlso" | specStmts 5.4.2, `S5_4_2_isDefinedBy` | full | |
| 5.4.3 | rdf:value instance of Property, domain/range Resource | specStmts 5.4.3, `S5_4_utility` | full | |
| 5.4.3 | "rdf:value has no meaning on its own" | none | omitted | negative statement |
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
| RDF 1.1 Semantics 9 | RDFS rules rdfs2, 3, 5-13 as engine | `derive`, `closure`, `isClosed`, `derive_sound`, `closure_sound` | simplified | rules rdfs1, 4a, 4b omitted (they only add `x type Resource` / datatype typing); fuel 3 rounds, certified closed for the three graphs |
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
- Earlier fragment: `Owl2Verify/SemWeb/RdfSemantics.lean` is imported and reused (its `RdfsInterpS`, `rdfsModel`). Its headline findings (RS-1..RS-5) concern Appendix A of RDF 1.1 Semantics, not RDF Schema; they are not re-stated here. The full model reproduces the fragment's axiomatic triples exactly (`mtAxioms_sat`).

## Stated claims not proved

- 3.1, 3.2 "more than one rdfs:range / rdfs:domain": proved for two values; the n-ary statement follows by repeating the argument and is not stated as a separate theorem.
- 5.1.2-5.1.4 "Whilst formally it is no different": proved as renaming symmetry of three graphs (`container_classes_symmetric`), not as invariance of RDFS entailment under permuting the three classes.
- 2 "Associated with each class is a set, the class extension": the model theory object, taken from the fragment, not re-derived.
- 2.6, 2.7: the non-entailment of `rdf:HTML`/`rdf:XMLLiteral` rows is shown only as non-derivability (the earlier full translation of RDF 1.1 Semantics proves the Class rows invalid, O6 there).
- 5.3.3 and 5.2.4: non-entailment shown as non-derivability, no countermodel.
- Completeness of the rule engine for ground RDFS entailment on schema triples is not claimed or proved.

## Observations

- O1 (5.3.3, possible specification defect, new): "S rdf:predicate P states that S is an instance of rdf:Statement, that P is an instance of rdf:Property and that the predicate of S is P." The stated range of rdf:predicate is `rdfs:Resource` ("The rdfs:domain of rdf:predicate is rdf:Statement and the rdfs:range is rdfs:Resource", also Table 6.2, the namespace document and RDF 1.1 Semantics), so `P rdf:type rdf:Property` does not follow; the rules derive it for none of the graphs (`S5_3_3_predicate_not_Property`). Choice: transcribed both sentences; only the range statement is entailed (`S5_3_reification`). Not in the earlier audit (no mention in `audit/semweb`). Probably a prose slip from RDF 1.0, since the same wording is in the 2004 text; no countermodel was built, so the claim is "not derived", not "refuted".
- O2 (5.2.4 and Note in 5.2): "states that L is an instance of rdf:List that has one item; that item can be indicated using the rdf:first property" against "RDFS does not require ... that a list-like structure have a first element". Choice: only the instance part is formal (`S5_2_lists`); no rdf:first triple is derived (`S5_2_4_rest_nil_no_first`). Not in the earlier audit; not a defect (the first sentence is informal).
- O3 (2.6, 2.7, Section 9 of RDF 1.1 Semantics): the document says rdf:HTML and rdf:XMLLiteral are instances of rdfs:Datatype and subclasses of rdfs:Literal (marked non-normative) and the namespace document says the same; RDF 1.1 Semantics lets RDF interpretations "fail to recognize" them, and its list of "rdfs-valid triples" has `rdf:XMLLiteral rdf:type rdfs:Class` and `rdf:HTML rdf:type rdfs:Class`. The rule engine does not derive them from the axiomatic triples (`doc_vs_mt_closure`, `mt_valid_vs`, `S2_6_7_HTML_XMLLiteral_not_derived`). Choice: statements transcribed with the normative flag false. Already in the earlier audit (coverage/rdf-semantics.md, O6; counter-proved there).
- O4 (Table 6.1 against the rdf: and rdfs: namespace documents): four of the fifteen comments differ: Literal ("e.g." in the table, "eg." in the document), rdf:langString, rdf:HTML, rdf:XMLLiteral (table "The class of ... literal values", document "The datatype of ..."). The 16 comments of Table 6.2 agree exactly (`comments_vs_doc`). Choice: both transcribed; no semantic effect. New.
- O5 (Table 6.1 against Sections 2.5-2.7): the table lists rdf:langString, rdf:HTML, rdf:XMLLiteral as classes; the prose calls them instances of rdfs:Datatype; "rdfs:Datatype ... subclass of rdfs:Class" makes them classes, so the table rows follow (`tab61_in_prose_closure`). The namespace documents likewise never state `rdf:type rdfs:Class` for them. Choice: both forms kept (`tab61_vs_prose`). New, editorial.
- O6 (namespace documents against the prose): the rdf: document has five terms not in RDF Schema 1.1: rdf:PlainLiteral, rdf:JSON, rdf:CompoundLiteral, rdf:language, rdf:direction (the last two have a domain and no range); it has no rdf:_n. RDF 1.1 Semantics adds `rdf:_n rdfs:domain rdfs:Resource` and `rdfs:range rdfs:Resource` for every n, which neither RDF Schema 1.1 nor the namespace documents state (`mt_cmp_extra`, `cmp_not_in_doc`). Choice: exact difference lists proved. New.
- O7 (normative status): "5.1 Container Classes and Properties This section is non-normative", likewise 5.2, 5.3, 2.6, 2.7, 4, 6. The sentences that give the domain and range of rdf:first, rdf:rest, rdf:subject, rdf:predicate, rdf:object and the sub-property relation of container membership properties therefore sit in non-normative sections of RDF Schema 1.1; they are normative only through the axiomatic triples of RDF 1.1 Semantics. Choice: `Stmt.normative` flag records the status of the enclosing section. New, editorial.
- O8 (5.1.1): "The rdfs:Container class is a super-class of the RDF Container classes" does not state that rdfs:Container is an instance of rdfs:Class; Table 6.1 and the namespace document do. Choice: instance statement included in the 5.1.1 row, derivable (`mt_valid_vs`). New, editorial.
- O9 (3.4, 3.5): "The rdfs:subClassOf property is transitive" and the same for rdfs:subPropertyOf; RDF 1.1 Semantics also makes both reflexive on classes/properties, which Schema does not say. Choice: only transitivity stated as a theorem (`S3_4_subClassOf_transitive`); reflexivity is the engine rules rdfs6 and rdfs10. New, editorial.
- O10 (errata): the errata page lists #15 (markup, Schema) and #31 ("Inconsistent description of the domain of rdf:property", Schema), both editorial and fixed in RDF 1.2; the page gives no text of the proposed change, so it could not be compared. The statement in 3.1-3.2 "The rdfs:domain of rdfs:range is the class rdf:Property" agrees with the namespace document and Table 6.2. Not modelled.
