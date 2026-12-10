# SKOS Simple Knowledge Organization System Reference: Lean translation coverage

## Documents

- SKOS Simple Knowledge Organization System Reference, W3C Recommendation 18 August 2009, https://www.w3.org/TR/skos-reference/ (all sections, Appendix A, B SKOS-XL, C, D, Examples 1-90). Saved text under the scratch directory.
- Errata page https://www.w3.org/2006/07/SWD/SKOS/reference/20090811-errata: used for S14 (2011) and the 2013 reclassification of S48 and S58.
- Earlier fragment: `Owl2Verify/SemWeb/Vocabularies.lean`, report `audit/semweb/vocabularies.md` (not edited).

Lean files: `Owl2Verify/SemWeb/Full/Skos.lean` and `Skos/{Syntax,Semantics,Rules,Soundness,Herbrand,ExamplesA,ExamplesB}.lean` (2677 lines, 189 theorems, about 108 of them example checks for Examples 1-90 plus the Section 1 graphs).

## Summary

About 100 items: vocabulary tables, S1-S62 (plus the S14 as-printed variant), Appendix A table, examples, conventions, appendices C and D. Statements S1-S62: 60 full, 2 simplified (S12, S51), 0 parameter. Omitted: Appendix C files (not in the text), the informal conventions of Sections 5-8 (not normative), BCP47 case-insensitivity.

Limits in plain words:
1. Typed-literal datatypes are an arbitrary map; plain-literal ranges are simplified, and language tags compare as strings (no case folding).
2. The checker is a fuel-bounded rule closure, not complete: consistency is proved by a Herbrand certificate, inconsistency by a clash found in the closure. Example 43 (functional memberList) cannot be certified by merging and is proved by hand/substitution.
3. The semantics is a minimal RDFS/OWL-style one defined inside the module, not the official OWL 2 RDF-Based semantics; some entailments need extra "witness" triples for untyped skos:member objects (Examples 40, 41, 44).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1-9 | SKOS vocabulary (Table 1, 32 terms) | `SkosV`, `SkosV.all`, `names_nodup`, `sectionVocabulary_agrees` | full | |
| B.1 | SKOS-XL vocabulary (6 terms) | `XlV`, `XlV.all_length` | full | |
| A | Appendix A table | `SkosV.appendixALabel` | simplified | Label for hasTopConcept is literally "label" in the REC; copied. |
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
| App A / Sec 3-9 | S12 definition: The rdfs:range of each of skos:prefLabel, skos:altLabel and skos:hiddenLabel is the class of RDF plain literal | `Owl2Verify.SemWeb.Full.Skos.S12` | simplified | "plain literal" is a term without datatype (RDF 1.0 reading); no datatype maps. |
| App A / Sec 3-9 | S13 integrity: skos:prefLabel, skos:altLabel and skos:hiddenLabel are pairwise disjoint properties. | `Owl2Verify.SemWeb.Full.Skos.S13` | full |  |
| App A / Sec 3-9 | S14 integrity: A resource has no more than one value of skos:prefLabel per language tag, and no more than one value of skos:p | `Owl2Verify.SemWeb.Full.Skos.S14` | full | Erratum reading (no two prefLabels with the same tag or both untagged). |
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
| App A / Sec 3-9 | S35 definition: skos:memberList is an instance of owl:FunctionalProperty. | `Owl2Verify.SemWeb.Full.Skos.S35` | full |  |
| App A / Sec 3-9 | S36 definition: For any resource, every item in the list given as the value of the skos:memberList property is also a value of | `Owl2Verify.SemWeb.Full.Skos.S36` | full |  |
| App A / Sec 3-9 | S37 integrity: skos:Collection is disjoint with each of skos:Concept and skos:ConceptScheme. | `Owl2Verify.SemWeb.Full.Skos.S37` | full |  |
| App A / Sec 3-9 | S38 definition: skos:mappingRelation, skos:closeMatch, skos:exactMatch, skos:broadMatch, skos:narrowMatch and skos:relatedMatc | `Owl2Verify.SemWeb.Full.Skos.S38` | full |  |
| App A / Sec 3-9 | S39 definition: skos:mappingRelation is a sub-property of skos:semanticRelation. | `Owl2Verify.SemWeb.Full.Skos.S39` | full |  |
| App A / Sec 3-9 | S40 definition: skos:closeMatch, skos:broadMatch, skos:narrowMatch and skos:relatedMatch are each sub-properties of skos:mappi | `Owl2Verify.SemWeb.Full.Skos.S40` | full |  |
| App A / Sec 3-9 | S41 definition: skos:broadMatch is a sub-property of skos:broader, skos:narrowMatch is a sub-property of skos:narrower, and sk | `Owl2Verify.SemWeb.Full.Skos.S41` | full |  |
| App A / Sec 3-9 | S42 definition: skos:exactMatch is a sub-property of skos:closeMatch. | `Owl2Verify.SemWeb.Full.Skos.S42` | full |  |
| App A / Sec 3-9 | S43 definition: skos:narrowMatch is owl:inverseOf the property skos:broadMatch. | `Owl2Verify.SemWeb.Full.Skos.S43` | full | Functional memberList: hand-proved entailment Ex 43; no equality reasoning in the checker. |
| App A / Sec 3-9 | S44 definition: skos:relatedMatch, skos:closeMatch and skos:exactMatch are each instances of owl:SymmetricProperty. | `Owl2Verify.SemWeb.Full.Skos.S44` | full |  |
| App A / Sec 3-9 | S45 definition: skos:exactMatch is an instance of owl:TransitiveProperty. | `Owl2Verify.SemWeb.Full.Skos.S45` | full |  |
| App A / Sec 3-9 | S46 integrity: skos:exactMatch is disjoint with each of the properties skos:broadMatch and skos:relatedMatch. | `Owl2Verify.SemWeb.Full.Skos.S46` | full | Integrity condition; not expressible in OWL 2 DL (earlier audit VOC-3); here checked by clash search. |
| App A / Sec B | S47 definition: skosxl:Label is an instance of owl:Class. | `Owl2Verify.SemWeb.Full.Skos.S47` | full |  |
| App A / Sec B | S48 integrity: skosxl:Label is disjoint with each of skos:Concept, skos:ConceptScheme and skos:Collection. | `Owl2Verify.SemWeb.Full.Skos.S48` | full | Reclassified as integrity condition by the 2013 erratum. |
| App A / Sec B | S49 definition: skosxl:literalForm is an instance of owl:DatatypeProperty. | `Owl2Verify.SemWeb.Full.Skos.S49` | full |  |
| App A / Sec B | S50 definition: The rdfs:domain of skosxl:literalForm is the class skosxl:Label. | `Owl2Verify.SemWeb.Full.Skos.S50` | full |  |
| App A / Sec B | S51 definition: The rdfs:range of skosxl:literalForm is the class of RDF plain literals. | `Owl2Verify.SemWeb.Full.Skos.S51` | simplified | "plain literal" is a term without datatype (RDF 1.0 reading); no datatype maps. |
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
| C | Appendix C RDF files | none | omitted | Not part of the text of the Recommendation. |

## Validation

- Every file compiles with zero errors (single-file `lake env lean` with `-o`/`-i`); the umbrella `Skos.lean` compiles.
- `#print axioms` on the main theorems (checker soundness, examples, Example 43): only `propext`, `Quot.sound`.
- grep for sorry, axiom, native_decide, unsafe, partial, opaque: no use (one match is the word "axiom" in a doc comment).
- Examples are checked with `decide +kernel`; closure fuel 3 or 5.

## Stated claims not proved

None left in the files. Not claimed: completeness of the checker, and equality reasoning for functional properties in the closure.

## Observations

1. S14 as printed ("no two prefLabels with the same language tag") versus the 2011 erratum (also no two untagged): both are stated (`S14`, `S14printed`); already in the earlier audit.
2. S12 "RDF plain literals" is RDF 1.0 terminology; modelled as term without datatype. New.
3. Section 8.6.2 says "the graph in example 26 above entails that A, B and C ..." but Example 26 has no C. Already in earlier audit.
4. Appendix A gives "Label: label" for skos:hasTopConcept. New.
5. S27 and S46 are not OWL 2 DL expressible; here they are checked by clash search (Examples 27, 45-47). Already in earlier audit (VOC-3).
6. Section 5.6.3 refers to SKOS-XL as "Appendix A" (should be B). New.
7. S48 and S58 placed among definitions in the REC but are integrity conditions per the 2013 erratum. Already known from errata.
