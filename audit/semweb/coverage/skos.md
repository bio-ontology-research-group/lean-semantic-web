# SKOS Simple Knowledge Organization System Reference: Lean translation coverage

## Documents

- SKOS Simple Knowledge Organization System Reference, W3C Recommendation 18 August 2009, https://www.w3.org/TR/skos-reference/ (all sections, Appendix A, B SKOS-XL, C, D, Examples 1-90). Saved text under the scratch directory.
- Errata page https://www.w3.org/2006/07/SWD/SKOS/reference/20090811-errata: used for S14 (2011) and the 2013 reclassification of S48 and S58.
- Fetched in the completion pass, for the delegated notions of plain literal and language tag: RDF Concepts and Abstract Syntax (W3C REC 10 February 2004, https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/, Section 6.5), RDF 1.1 Concepts and Abstract Syntax (https://www.w3.org/TR/rdf11-concepts/, Section 3.3), RFC 5646 (BCP 47, https://www.rfc-editor.org/rfc/rfc5646.txt, Section 2.1.1). Saved under the scratch directory of the completion pass.
- Earlier fragment: `Owl2Verify/SemWeb/Vocabularies.lean`, report `audit/semweb/vocabularies.md` (not edited). Review report: `audit/semweb/newdefects/vocab1.md` (NVOC-1 to NVOC-7).

Lean files: `Owl2Verify/SemWeb/Full/Skos.lean` and `Skos/{Syntax,Semantics,Rules,Soundness,Herbrand,ExamplesA,ExamplesB,ExamplesC,Appendix,Conventions}.lean`.

## Summary

90 rows in the coverage table: 84 full, 0 simplified, 5 parameter, 0 omitted, 1 informative. Statements S1-S62 (plus the S14 as-printed variant): all full. Lean: 3479 lines in 11 files, 233 theorems and 5 anonymous examples (about 125 of the theorems check the document's examples, notes and appendix tables).

Limits in plain words:
1. The semantics is a minimal RDFS/OWL Full one defined inside the module, not the official OWL 2 RDF-Based semantics; typed literals get arbitrary values except that they are assumed never to equal a plain literal.
2. The checker is a fuel-bounded rule closure, not complete: consistency is proved by a Herbrand certificate, inconsistency by a clash in the closure; Example 43 (functional memberList) needs a hand proof, and some entailments need extra "witness" triples for untyped skos:member objects (Examples 40, 41, 44).
3. Examples are transcribed by hand from Turtle (no Turtle parser), and language tags are compared up to case but not checked against the BCP 47 grammar.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1-9 | SKOS vocabulary (Table 1, 32 terms) | `SkosV`, `SkosV.all`, `names_nodup`, `sectionVocabulary_agrees` | full | |
| B.1 | SKOS-XL vocabulary (6 terms) | `XlV`, `XlV.all_length` | full | |
| A | Appendix A table, "Label:" fields | `SkosV.appendixALabel` | full | Transcribed verbatim; the label for hasTopConcept is literally "label" in the REC (Observation 4). Was "simplified" before the completion pass although nothing was left out. |
| D | Removed terms | `removedTerms_not_current` | full | |
| App A / Sec 3-9 | S1 definition: skos:Concept is an instance of owl:Class. | `Owl2Verify.SemWeb.Full.Skos.S1` | full |  |
| App A / Sec 3-9 | S2 definition: skos:ConceptScheme is an instance of owl:Class. | `Owl2Verify.SemWeb.Full.Skos.S2` | full |  |
| App A / Sec 3-9 | S3 definition: skos:inScheme, skos:hasTopConcept and skos:topConceptOf are each instances of owl:ObjectProperty. | `Owl2Verify.SemWeb.Full.Skos.S3` | full |  |
| App A / Sec 3-9 | S4 definition: The rdfs:range of skos:inScheme is the class skos:ConceptScheme. | `Owl2Verify.SemWeb.Full.Skos.S4` | full |  |
| App A / Sec 3-9 | S5 definition: The rdfs:domain of skos:hasTopConcept is the class skos:ConceptScheme. | `Owl2Verify.SemWeb.Full.Skos.S5` | full |  |
| App A / Sec 3-9 | S6 definition: The rdfs:range of skos:hasTopConcept is the class skos:Concept. | `Owl2Verify.SemWeb.Full.Skos.S6` | full |  |
| App A / Sec 3-9 | S7 definition: skos:topConceptOf is a sub-property of skos:inScheme. | `Owl2Verify.SemWeb.Full.Skos.S7` | full |  |
| App A / Sec 3-9 | S8 definition: skos:topConceptOf is owl:inverseOf the property skos:hasTopConcept. | `Owl2Verify.SemWeb.Full.Skos.S8` | full |  |
| App A / Sec 3-9 | S9 integrity: skos:ConceptScheme is disjoint with skos:Concept. | `Owl2Verify.SemWeb.Full.Skos.S9` | full |  |
| App A / Sec 3-9 | S10 definition: skos:prefLabel, skos:altLabel and skos:hiddenLabel are each instances of owl:AnnotationProperty. | `Owl2Verify.SemWeb.Full.Skos.S10` | full |  |
| App A / Sec 3-9 | S11 definition: skos:prefLabel, skos:altLabel and skos:hiddenLabel are each sub-properties of rdfs:label. | `Owl2Verify.SemWeb.Full.Skos.S11` | full |  |
| App A / Sec 3-9 | S12 definition: The rdfs:range of each of skos:prefLabel, skos:altLabel and skos:hiddenLabel is the class of RDF plain literal | `Owl2Verify.SemWeb.Full.Skos.S12`, `Lit11`, `Lit11.isPlain_toTerm`, `s12_xsdString_consistent` | full | Plain literal = lexical form with optional tag ([RDF-CONCEPTS] 2004), which is the same class as RDF 1.1 simple literals (`xsd:string`) plus `rdf:langString` (`Lit11`). The assumption about other datatypes is a separate row (datatype map). |
| App A / Sec 3-9 | S13 integrity: skos:prefLabel, skos:altLabel and skos:hiddenLabel are pairwise disjoint properties. | `Owl2Verify.SemWeb.Full.Skos.S13` | full |  |
| App A / Sec 3-9 | S14 integrity: A resource has no more than one value of skos:prefLabel per language tag, and no more than one value of skos:p | `Owl2Verify.SemWeb.Full.Skos.S14`, `s14_tag_case_not_consistent` | full | Erratum reading (no two prefLabels with the same tag or both untagged). Tags compared up to ASCII case since the completion pass. |
| App A / Sec 3-9 | S14printed integrity: A resource has no more than one value of skos:prefLabel per language tag. | `Owl2Verify.SemWeb.Full.Skos.S14printed` | full | As printed (tagged only); variant for comparison. |
| App A / Sec 3-9 | S15 definition: skos:notation is an instance of owl:DatatypeProperty. | `Owl2Verify.SemWeb.Full.Skos.S15` | full |  |
| App A / Sec 3-9 | S16 definition: skos:note, skos:changeNote, skos:definition, skos:editorialNote, skos:example, skos:historyNote and skos:scope | `Owl2Verify.SemWeb.Full.Skos.S16` | full |  |
| App A / Sec 3-9 | S17 definition: skos:changeNote, skos:definition, skos:editorialNote, skos:example, skos:historyNote and skos:scopeNote are ea | `Owl2Verify.SemWeb.Full.Skos.S17` | full |  |
| App A / Sec 3-9 | S18 definition: skos:semanticRelation, skos:broader, skos:narrower, skos:related, skos:broaderTransitive and skos:narrowerTran | `Owl2Verify.SemWeb.Full.Skos.S18` | full |  |
| App A / Sec 3-9 | S19 definition: The rdfs:domain of skos:semanticRelation is the class skos:Concept. | `Owl2Verify.SemWeb.Full.Skos.S19` | full |  |
| App A / Sec 3-9 | S20 definition: The rdfs:range of skos:semanticRelation is the class skos:Concept. | `Owl2Verify.SemWeb.Full.Skos.S20` | full |  |
| App A / Sec 3-9 | S21 definition: skos:broaderTransitive, skos:narrowerTransitive and skos:related are each sub-properties of skos:semanticRelat | `Owl2Verify.SemWeb.Full.Skos.S21` | full |  |
| App A / Sec 3-9 | S22 definition: skos:broader is a sub-property of skos:broaderTransitive, and skos:narrower is a sub-property of skos:narrower | `Owl2Verify.SemWeb.Full.Skos.S22` | full |  |
| App A / Sec 3-9 | S23 definition: skos:related is an instance of owl:SymmetricProperty. | `Owl2Verify.SemWeb.Full.Skos.S23` | full |  |
| App A / Sec 3-9 | S24 definition: skos:broaderTransitive and skos:narrowerTransitive are each instances of owl:TransitiveProperty. | `Owl2Verify.SemWeb.Full.Skos.S24` | full |  |
| App A / Sec 3-9 | S25 definition: skos:narrower is owl:inverseOf the property skos:broader. | `Owl2Verify.SemWeb.Full.Skos.S25` | full |  |
| App A / Sec 3-9 | S26 definition: skos:narrowerTransitive is owl:inverseOf the property skos:broaderTransitive. | `Owl2Verify.SemWeb.Full.Skos.S26` | full |  |
| App A / Sec 3-9 | S27 integrity: skos:related is disjoint with the property skos:broaderTransitive. | `Owl2Verify.SemWeb.Full.Skos.S27` | full | Integrity condition; not expressible in OWL 2 DL (earlier audit VOC-3); here checked by clash search. |
| App A / Sec 3-9 | S28 definition: skos:Collection and skos:OrderedCollection are each instances of owl:Class. | `Owl2Verify.SemWeb.Full.Skos.S28` | full |  |
| App A / Sec 3-9 | S29 definition: skos:OrderedCollection is a sub-class of skos:Collection. | `Owl2Verify.SemWeb.Full.Skos.S29` | full |  |
| App A / Sec 3-9 | S30 definition: skos:member and skos:memberList are each instances of owl:ObjectProperty. | `Owl2Verify.SemWeb.Full.Skos.S30` | full |  |
| App A / Sec 3-9 | S31 definition: The rdfs:domain of skos:member is the class skos:Collection. | `Owl2Verify.SemWeb.Full.Skos.S31` | full |  |
| App A / Sec 3-9 | S32 definition: The rdfs:range of skos:member is the union of classes skos:Concept and skos:Collection. | `Owl2Verify.SemWeb.Full.Skos.S32` | full |  |
| App A / Sec 3-9 | S33 definition: The rdfs:domain of skos:memberList is the class skos:OrderedCollection. | `Owl2Verify.SemWeb.Full.Skos.S33` | full |  |
| App A / Sec 3-9 | S34 definition: The rdfs:range of skos:memberList is the class rdf:List. | `Owl2Verify.SemWeb.Full.Skos.S34` | full |  |
| App A / Sec 3-9 | S35 definition: skos:memberList is an instance of owl:FunctionalProperty. | `Owl2Verify.SemWeb.Full.Skos.S35` | full | Example 43 (functional memberList) is a hand-proved entailment (`ex43_entails`): the checker has no equality reasoning. (This note stood on the S43 row by mistake before the completion pass.) |
| App A / Sec 3-9 | S36 definition: For any resource, every item in the list given as the value of the skos:memberList property is also a value of | `Owl2Verify.SemWeb.Full.Skos.S36` | full |  |
| App A / Sec 3-9 | S37 integrity: skos:Collection is disjoint with each of skos:Concept and skos:ConceptScheme. | `Owl2Verify.SemWeb.Full.Skos.S37` | full |  |
| App A / Sec 3-9 | S38 definition: skos:mappingRelation, skos:closeMatch, skos:exactMatch, skos:broadMatch, skos:narrowMatch and skos:relatedMatc | `Owl2Verify.SemWeb.Full.Skos.S38` | full |  |
| App A / Sec 3-9 | S39 definition: skos:mappingRelation is a sub-property of skos:semanticRelation. | `Owl2Verify.SemWeb.Full.Skos.S39` | full |  |
| App A / Sec 3-9 | S40 definition: skos:closeMatch, skos:broadMatch, skos:narrowMatch and skos:relatedMatch are each sub-properties of skos:mappi | `Owl2Verify.SemWeb.Full.Skos.S40` | full |  |
| App A / Sec 3-9 | S41 definition: skos:broadMatch is a sub-property of skos:broader, skos:narrowMatch is a sub-property of skos:narrower, and sk | `Owl2Verify.SemWeb.Full.Skos.S41` | full |  |
| App A / Sec 3-9 | S42 definition: skos:exactMatch is a sub-property of skos:closeMatch. | `Owl2Verify.SemWeb.Full.Skos.S42` | full |  |
| App A / Sec 3-9 | S43 definition: skos:narrowMatch is owl:inverseOf the property skos:broadMatch. | `Owl2Verify.SemWeb.Full.Skos.S43` | full |  |
| App A / Sec 3-9 | S44 definition: skos:relatedMatch, skos:closeMatch and skos:exactMatch are each instances of owl:SymmetricProperty. | `Owl2Verify.SemWeb.Full.Skos.S44` | full |  |
| App A / Sec 3-9 | S45 definition: skos:exactMatch is an instance of owl:TransitiveProperty. | `Owl2Verify.SemWeb.Full.Skos.S45` | full |  |
| App A / Sec 3-9 | S46 integrity: skos:exactMatch is disjoint with each of the properties skos:broadMatch and skos:relatedMatch. | `Owl2Verify.SemWeb.Full.Skos.S46` | full | Integrity condition; not expressible in OWL 2 DL (earlier audit VOC-3); here checked by clash search. |
| App A / Sec B | S47 definition: skosxl:Label is an instance of owl:Class. | `Owl2Verify.SemWeb.Full.Skos.S47` | full |  |
| App A / Sec B | S48 integrity: skosxl:Label is disjoint with each of skos:Concept, skos:ConceptScheme and skos:Collection. | `Owl2Verify.SemWeb.Full.Skos.S48` | full | Reclassified as integrity condition by the 2013 erratum. |
| App A / Sec B | S49 definition: skosxl:literalForm is an instance of owl:DatatypeProperty. | `Owl2Verify.SemWeb.Full.Skos.S49` | full |  |
| App A / Sec B | S50 definition: The rdfs:domain of skosxl:literalForm is the class skosxl:Label. | `Owl2Verify.SemWeb.Full.Skos.S50` | full |  |
| App A / Sec B | S51 definition: The rdfs:range of skosxl:literalForm is the class of RDF plain literals. | `Owl2Verify.SemWeb.Full.Skos.S51` | full | As S12. |
| App A / Sec B | S52 definition: skosxl:Label is a sub-class of a restriction on skosxl:literalForm cardinality exactly 1. | `Owl2Verify.SemWeb.Full.Skos.S52` | full |  |
| App A / Sec B | S53 definition: skosxl:prefLabel, skosxl:altLabel and skosxl:hiddenLabel are each instances of owl:ObjectProperty. | `Owl2Verify.SemWeb.Full.Skos.S53` | full |  |
| App A / Sec B | S54 definition: The rdfs:range of each of skosxl:prefLabel, skosxl:altLabel and skosxl:hiddenLabel is the class skosxl:Label. | `Owl2Verify.SemWeb.Full.Skos.S54` | full |  |
| App A / Sec B | S55 definition: The property chain (skosxl:prefLabel, skosxl:literalForm) is a sub-property of skos:prefLabel. | `Owl2Verify.SemWeb.Full.Skos.S55` | full |  |
| App A / Sec B | S56 definition: The property chain (skosxl:altLabel, skosxl:literalForm) is a sub-property of skos:altLabel. | `Owl2Verify.SemWeb.Full.Skos.S56` | full |  |
| App A / Sec B | S57 definition: The property chain (skosxl:hiddenLabel, skosxl:literalForm) is a sub-property of skos:hiddenLabel. | `Owl2Verify.SemWeb.Full.Skos.S57` | full |  |
| App A / Sec B | S58 integrity: skosxl:prefLabel, skosxl:altLabel and skosxl:hiddenLabel are pairwise disjoint properties. | `Owl2Verify.SemWeb.Full.Skos.S58` | full | Reclassified as integrity condition by the 2013 erratum. |
| App A / Sec B | S59 definition: skosxl:labelRelation is an instance of owl:ObjectProperty. | `Owl2Verify.SemWeb.Full.Skos.S59` | full |  |
| App A / Sec B | S60 definition: The rdfs:domain of skosxl:labelRelation is the class skosxl:Label. | `Owl2Verify.SemWeb.Full.Skos.S60` | full |  |
| App A / Sec B | S61 definition: The rdfs:range of skosxl:labelRelation is the class skosxl:Label. | `Owl2Verify.SemWeb.Full.Skos.S61` | full |  |
| App A / Sec B | S62 definition: skosxl:labelRelation is an instance of owl:SymmetricProperty. | `Owl2Verify.SemWeb.Full.Skos.S62` | full |  |
| 1.3-1.5 | Graphs and entailments | `ex13a_consistent`, `exDogCat_not_consistent`, `ex15_*` | full | |
| 3-10 | Examples 1-39 | `ExamplesA` | full | Each consistent / not consistent / entailment / non-entailment checked. |
| 9-10, B, D | Examples 40-90 | `ExamplesB` | full | Ex 43 by hand proof; XL examples against XL statements. |
| C | Appendix C RDF files | none | informative | Not part of the text of the Recommendation: the RDF files are separate namespace documents and C.1-C.5 only say where they are served. |
| 1.4 | Integrity conditions versus statements of definition ("All other statements ... serve only to support logical inferences") | `Kind`, `Statement`, `integrityNumbers_eq`, `definitionStatements` | full | Added in the completion pass (the item was translated but had no row). |
| 1.4, 1.8 | Consistency: "an RDF graph will be inconsistent with the SKOS data model if that graph and the SKOS data model ... taken together lead to a logical contradiction" | `ConsistentWrt`, `Consistent`, `ConsistentXL`, `exDogCat_not_consistent` | full | Row added. |
| 1.5 | Entailment; "removing something will never make the remaining data inconsistent" | `EntailsWrt`, `consistent_subgraph`, `entails_mono` | full | Row added. |
| 1.7.1 | Prose statement forms ("is an instance of", "is a sub-property of", "the rdfs:range of"), and the conditions on `I`/`IEXT` for statements that are not triples | `Axiom`, `Axiom.holds`, `Axiom.triple_holds_iff`, `isInst`, `subProp`, `domOf`, `rngOf`, `invOf`, `disjC` | full | Row added. |
| 1.7.1, [RDF-SEMANTICS], [OWL-SEMANTICS] | The RDF / RDFS / OWL Full semantics that the statements are read in | `Interp`, `BaseSem` | parameter | The RDF / RDFS / OWL Full semantics is another specification; `Interp` is the explicit structure it is delegated to, with the semantic conditions of the vocabulary the statements and examples use (sub-property, sub-class, domain, range, inverse, symmetric, transitive, functional, disjointWith, sameAs, differentFrom). |
| 1.7.1, [RDF-SEMANTICS] | Datatype map for typed literals | `Interp.iTyped`, `Interp.plain_ne_typed` | parameter | The datatype map of RDF Semantics is the argument `Interp.iTyped`; the one assumption made on it is that typed literals do not denote plain literals (`Interp.plain_ne_typed`); `s12_otherDatatype_not_consistent` records the consequence. |
| 1.7.2 | URI abbreviations (Table 1) and relative URIs against `<http://example.org/ns/>` | `Ns`, `Ns.uri`, `Voc.uri`, `relUri` | full | Checks of the two worked expansions of 1.7.2 (`skos:Concept`, `<example>`). Row added. |
| 1.7.3 | Examples in Turtle with the given prefixes and base; Turtle collections `( ... )` | `rdfList`, `ex1` ... `ex90` | parameter | Turtle is another specification: each example's Turtle text is transcribed into a `Graph` (`rdfList` for collections), and the transcription is the argument of each check. |
| 2 | "All URIs in the SKOS vocabulary are constructed by appending a local name ... to the SKOS namespace URI" | `Voc.uri`, `appendix_uris` | full | Row added; checked against every URI field of Appendix A and B.5. |
| 5.1, [RDF-CONCEPTS] 6.5, [BCP47] | Plain literal = lexical form plus optional language tag; tags compared without regard to case | `Term.plain`, `tagKey`, `normTag`, `Interp.iPlain_case`, `Term.norm`, `plain_tag_case` | full | New in the completion pass. The 2004 RDF Concepts (cited) normalises tags to lower case; RFC 5646 2.1.1 maps 'A'-'Z' to 'a'-'z'. Was "omitted: BCP47 case-insensitivity" before. |
| 5.1, [BCP47] | "conforming to the syntax defined by [BCP47]" (well-formedness of a tag) | `convLangTagsWellFormed`, `lang_tag_check` | parameter | Every plain literal's tag satisfies a well-formedness test `wellFormed`, the argument standing for the RFC 5646 ABNF; no SKOS statement or example depends on it. |
| 6.5.4 | "a typed literal does not have a language tag, and a plain literal does not have a datatype URI" | `Term` (constructors `plain`, `typed`), `Term.defDistinct` | full | Row added. |
| 8.4 (note) | "skos:related is therefore also disjoint with skos:narrowerTransitive" | `related_disjoint_narrowerTransitive`, `related_narrowerTransitive_not_consistent` | full | Stated consequence, proved semantically and checked on a graph. Row added. |
| 10.4 (note) | "skos:exactMatch is therefore also disjoint with skos:narrowMatch" | `exactMatch_disjoint_narrowMatch`, `exactMatch_narrowMatch_not_consistent` | full | As above. Row added. |
| 8.6.2 | "the graph in example 26 above entails that <A>, <B> and <C> are each instances of skos:Concept" | `ex25_entails_concepts`, `ex26_entails_concepts` | full | Checked for Example 25 (the graph with <C>) and for Example 26 literally (<A>, <B>). Row added. |
| A.1, A.2 | Appendix A, every field of every entry (URI, Definition, Label, Disjoint classes, Super-classes, Super-properties, Inverse of, Domain, Range, Other characteristics) | `appendixA1`, `appendixA2`, `appendixA_terms`, `appendix_uris`, `appendix_sections_labels`, `appendixA_sound`, `appendixA_complete` | full | New: the 32 entries as data. Every fact of an entry is one of S1-S46, and every statement of S1-S46 of a kind the table has a field for is in the table. |
| B.5 | SKOS-XL Schema Overview, every field of the 6 entries | `appendixB5`, `appendixB5_sound`, `appendixB5_complete` | full | New; same two checks against S47-S62. |
| 4.6.3, 5.6.2, 6.5.1, 6.5.3, 8.1, 10.6.1 | Usage conventions with a checkable form (top concepts topmost in their scheme; label values plain literals; notation values typed literals; notations unique within a scheme; transitive super-properties not asserted; mapping properties across schemes) | `convTopConcept`, `convLabelsPlain`, `convNotationTyped`, `convUniqueNotation`, `convNoTransitiveAssertions`, `convMappingAcrossSchemes` | full | New. Not part of the data model, so they do not affect consistency; Boolean checks on a graph. Example 8 breaks the top-concept convention while consistent, as the text says. |
| 8.1 | Convention: skos:broader / skos:narrower assert only "direct (i.e., immediate)" links | `convDirectLinks`, `direct_links_check` | simplified | "Direct (i.e., immediate)" refers to the intended hierarchy, not to the graph, so it is the argument `direct`; every asserted broader / narrower link must satisfy it. Status simplified: "direct" refers to an intended hierarchy outside the graph; undefined, not another standard. |

## Validation

- Every file compiles with zero errors (single-file `lake env lean` with `-o`/`-i`, in dependency order); the umbrella `Skos.lean` compiles.
- `#print axioms` on the main theorems (checker soundness, certificate, examples, Example 43, the new note theorems and appendix checks): only `propext`, `Classical.choice`, `Quot.sound` (most use fewer).
- grep for sorry, axiom, native_decide, unsafe, partial, opaque: no use (one match is the word "axiom" in a doc comment).
- Examples are checked with `decide +kernel`; closure fuel 3 or 5.
- Examples 1-90 and the unnumbered graphs of Sections 1.3-1.5: each consistent / not consistent / entailment / non-entailment verdict of the text (`ExamplesA`, `ExamplesB`).
- Completion pass: Section 8.6.2 claim (`ex25_entails_concepts`, `ex26_entails_concepts`); notes of 8.4 and 10.4 (`related_disjoint_narrowerTransitive`, `exactMatch_disjoint_narrowMatch`, `related_narrowerTransitive_not_consistent`, `exactMatch_narrowMatch_not_consistent`); language tags up to case (`plain_tag_case`, `s14_tag_case_not_consistent`, `s14_tag_case_same_consistent`, `ex13_tag_case_not_consistent`, `s14_region_tags_consistent`, and the RFC 5646 "I-AMI" example in `Syntax`); RDF 1.1 literals (`s12_xsdString_consistent`, `s14_xsdString_not_consistent`, `s12_otherDatatype_not_consistent`); Section 1.7.2 URI expansions (examples in `Syntax`); Appendix A and B.5 against the body (`appendixA_terms`, `appendix_uris`, `appendix_sections_labels`, `appendixA_sound`, `appendixA_complete`, `appendixB5_sound`, `appendixB5_complete`); usage conventions (`ex8_breaks_topConcept_convention`, `ex13a_follows_topConcept_convention`, `ex21_follows_literal_conventions`, `ex20_follows_notation_convention`, `literal_conventions_broken`, `unique_notation_convention`, `transitive_assertion_convention`, `mapping_convention`).
- There is no official SKOS test suite; the document's own examples are the test cases.

## Stated claims not proved

None left in the files. The stated consequences found in the notes (8.4, 10.4, 8.6.2, 1.5) are proved. Not claimed: completeness of the checker, and equality reasoning for functional properties in the closure.

## Observations

1. S14 as printed ("no two prefLabels with the same language tag") versus the 2011 erratum (also no two untagged): both are stated (`S14`, `S14printed`); already in the earlier audit. Review (NVOC-1): already audited (2011 erratum).
2. S12 "RDF plain literals" is RDF 1.0 terminology; modelled as term without datatype. New. Review: refuted, RDF 1.1 Concepts keeps plain literals as simple literals (`xsd:string`) and `rdf:langString`; the earlier audit rejected the same candidate. The model now states that reading (`Lit11`), and S12/S51 are marked full.
3. Section 8.6.2 says "the graph in example 26 above entails that A, B and C ..." but Example 26 has no C. Already in earlier audit. Review (NVOC-3): already audited, typo. Checked both ways in the completion pass (`ex25_entails_concepts`, `ex26_entails_concepts`).
4. Appendix A gives "Label: label" for skos:hasTopConcept. New. Review (NVOC-4): confirmed, narrow (typo; the RDF file says "has top concept"; not in the SKOS errata).
5. S27 and S46 are not OWL 2 DL expressible; here they are checked by clash search (Examples 27, 45-47). Already in earlier audit (VOC-3). Review (NVOC-5): already audited.
6. Section 5.6.3 refers to SKOS-XL as "Appendix A" (should be B). New. Review (NVOC-6): confirmed, narrow (typo; not in the SKOS errata).
7. S48 and S58 placed among definitions in the REC but are integrity conditions per the 2013 erratum. Already known from errata. Review (NVOC-7): known (2013 erratum).
8. Section 1.5: "This is illustrated, for example, by the statement in Section 7 below that skos:broader and skos:narrower are inverse properties." The statement is S25 in Section 8 (Semantic Relations); Section 7 is Documentation Properties. Choice: none needed (`ex15_narrower_entails` checks the entailment the sentence gives). New in the completion pass; not in the earlier audit nor in the errata page. Editorial. Review (2nd round): CONFIRMED-NARROW, XVOC-1 (editorial; the live REC has the same text).
9. S14 says "per language tag" without saying whether "en" and "EN" are the same tag. Choice: the same tag, because the cited [RDF-CONCEPTS] (2004) 6.5 gives plain literals a tag "normalized to lowercase" and RFC 5646 2.1.1 treats ASCII case as insignificant (`Interp.iPlain_case`, `s14_tag_case_not_consistent`). The cited documents settle the intended reading, but S14 itself does not say it, and under RDF 1.1 "x"@en and "x"@EN are different terms with the same tag value (correction of the earlier "Not a defect": an ambiguity with a clearly intended reading). New. Review (2nd round): CONFIRMED-NARROW, XVOC-2 (qSKOS 2.0.4 and Skosify 2.3.0 treat `en` and `EN` as different tags; the Lean reading is the intended one and unchanged).
10. Appendix A and B.5 record the range "union of skos:Concept and skos:Collection" (S32, not an RDF triple) but not the plain-literal ranges of S12 and S51, nor the property disjointness S13/S27/S46/S58, the chains S55-S57, S14 or S36. With this, the tables agree exactly with the body (`appendixA_sound`, `appendixA_complete`, `appendixB5_sound`, `appendixB5_complete`): every fact they record is a statement, and every statement of a recorded kind is in them. Informative tables; no defect. New. Review (2nd round): refuted, no defect claimed (XVOC-3).

## Completion pass (December 2026)

Corrections from the review (`audit/semweb/newdefects/vocab1.md`):
- Observation 2 (S12 "RDF plain literals" as RDF 1.0 wording) was refuted. The Lean doc comments of `Term`, `Interp` and `Interp.IsPlain` now state the RDF 1.1 reading (simple literal = `xsd:string`, plus `rdf:langString`), `Lit11` with `Lit11.isPlain_toTerm` shows the two readings agree, and S12 and S51 are marked full. No Lean theorem claimed the refuted point as a defect.
- Review verdicts added to Observations 1-7.
- The S43 row carried a note about Example 43 (functional memberList) that belongs to S35; moved.

Rows moved to full: Appendix A labels (nothing was missing; the status was wrong), S12, S51, and BCP 47 case-insensitivity of language tags (was listed as omitted in the summary; now `tagKey`, `normTag`, `Interp.iPlain_case`, with the checker normalising tags in `consistent_of_closure`, `not_entails_of_closure` and `not_consistent_of_clashes`).

Rows added (19): Sections 1.4 (two), 1.5, 1.7.1 (two: statement forms; the RDF/RDFS/OWL semantics, simplified), the datatype map (simplified), 1.7.2, 1.7.3 (simplified), 2, 5.1 (case of tags, full; BCP 47 syntax, omitted), 6.5.4, the notes of 8.4 and 10.4, the claim of 8.6.2, Appendix A field by field, B.5 field by field, the usage conventions (full) and the "direct links" convention (omitted).

Lean changes: `Interp.iPlain_inj` now concludes equality of tags up to case, and `Interp.iPlain_case` is a new field; `Term.defDistinct` and the S14 clash compare tags up to case, and the S14 clash now requires `defDistinct` values (different lexical forms) instead of syntactically different terms; `herbrand` maps a plain literal to its lower-case form; `ModelOk` has a third conjunct (all tags in lower-case form); `consistent_of_ok`, `herbrand_satisfies`, `herbrand_iT`, `herbrand_holdsT`, `herbrand_iT_ground` and the hypotheses of `consistent_of_closure`, `not_entails_of_closure`, `not_consistent_of_clashes` changed accordingly (names kept; callers unchanged). New: `lowerC`, `tagKey`, `normTag`, `tagKeyOpt`, `Term.langKey`, `Term.norm`, `Triple.norm`, `iT_norm`, `holdsT_norm`, `Lit11`, `relUri`, `related_disjoint_narrowerTransitive`, `exactMatch_disjoint_narrowMatch`, files `Appendix.lean`, `ExamplesC.lean`, `Conventions.lean`. No declaration was renamed or deleted.

Still simplified or omitted, and why:
- RDF/RDFS/OWL Full semantics (simplified): only the semantic conditions the statements and examples use; the OWL 2 RDF-Based Semantics is another specification in full.
- Datatype map (simplified): typed literals are assumed never to denote plain literals; a faithful datatype map is delegated to RDF Semantics and XML Schema.
- Turtle examples (simplified): transcribed by hand; a Turtle parser is another specification.
- Appendix C files (informative): separate documents, not text of the Recommendation.
- BCP 47 tag syntax (omitted): the RFC 5646 grammar and registry are another specification; nothing in SKOS depends on it.
- "Direct" hierarchical links convention of 8.1 (omitted): not defined in terms of the graph.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-vocab.md` (SKOS items XVOC-1 to XVOC-3).

* Corrections: XVOC-2 (Observation 9): the text "Not a defect: the cited documents settle it" is replaced by "an ambiguity with a clearly intended reading", since S14 itself does not say how tags are compared and two SKOS tools take the other reading. No Lean change: the reviewer finds `s14_tag_case_not_consistent` and `s14_tag_case_same_consistent` faithful, and neither claims a defect.
* Review notes appended: Observation 8 (CONFIRMED-NARROW, XVOC-1), 9 (CONFIRMED-NARROW, XVOC-2), 10 (refuted, XVOC-3, no defect was claimed).
* Reviewer claims not followed: none.
* Rows moved to full: none. Counts unchanged (90 rows: 84 full, 3 simplified, 0 parameter, 3 omitted). The remaining simplified rows (RDF/RDFS/OWL Full semantics, datatype map, Turtle examples transcribed by hand) and omitted rows (Appendix C files, BCP 47 tag syntax, the "direct links" convention) each need another specification in full or have no graph definition; none is feasible as a small core-Lean addition.
* No Lean file of this module was changed, so none was recompiled.
