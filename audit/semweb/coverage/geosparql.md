# OGC GeoSPARQL 1.1: Lean translation coverage

## Documents

- Main: OGC GeoSPARQL – A Geographic Query Language for RDF Data, version 1.1, OGC Standard 22-047r1 (approved OGC Implementation Standard, publication date 2024-01-29). https://docs.ogc.org/is/22-047r1/22-047r1.html — saved as `semweb-audit-scratch/full/geosparql/src/22-047r1.html` (text: `spec.txt`).
- Ontology: GeoSPARQL 1.1 ontology `geo.ttl`. The given URL https://opengeospatial.github.io/ogc-geosparql/geosparql11/geo.ttl returned 404; the same path at git tag `1.1.0-ghpages` (https://raw.githubusercontent.com/opengeospatial/ogc-geosparql/1.1.0-ghpages/geosparql11/geo.ttl) was used — saved as `src/geo.ttl`.
- Comparison: OGC GeoSPARQL 1.0, OGC 11-052r4 (2012). The portal link https://portal.ogc.org/files/?artifact_id=47664 only redirected; read from https://docs.ogc.org/is/11-052r4/11-052r4.pdf — saved as `src/geosparql10.pdf` (text: `geosparql10.txt`). Only the DE-9IM tables (Tables 2 and 6 of 1.1, Table 2/Clause 8.2 of 1.0) and the function list of Annex B.2 were compared.

Lean files: `Owl2Verify/SemWeb/Full/GeoSparql.lean` and `Owl2Verify/SemWeb/Full/GeoSparql/{Basic, Relations, Vocab, Literals, Functions, Requirements, Rewrite, Examples}.lean`. No other `SemWeb/Full` module is imported; nothing was copied from one.

## Summary

113 items: 70 full, 5 simplified, 30 parameter, 0 omitted, 8 informative (Requirements 1-52 each one row; the rest are tables, ontology sections, function groups, annexes and the two comparison documents).

Lines of Lean: 3,440 (8 part files and the top file, largest 586). Theorems: 137; examples: 0. All checks are `decide`, `decide +kernel`, `rfl` or short structured proofs; no `native_decide`.

Three most important limits:

1. Geometry is never computed. The DE-9IM matrix of two geometries and every non-topological function (area, buffer, union, distance, ...) come from an oracle; only the pattern tables, the matching rules and stated laws (transpose, signatures, output format, empty input) are formal.
2. The WKT, GML, GeoJSON, KML and DGGS geometry bodies are not parsed: only the stated ABNF around them (the optional or required SRS IRI and its separator) is exact; validity of the body is a parameter.
3. The RDFS entailment regime and the GML schema hierarchy are explicit arguments (the six-rule closure run for a fixed number of rounds is one instance of the regime), and the requirement statements, Annex A test methods and the 10.7 prose conditions are transcribed or stated as predicates but not proved of real data.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2 | Conformance claims, parameter values | `Claim`, `Claim.wellParameterised`, `example_claim` | full |  |
| 2 / Fig. 1 | Requirements class dependency graph | `ClaimsClosed` (parameter `deps`) | parameter | Figure 1 is an image (Obs. 27) |
| 6.2 | Namespace table | `namespaces`, `nsLookup`, `expand`, `geo_prefix`, `geof_prefix` | full |  |
| 6.3 | Placeholder IRIs | `placeholderPrefixes`, `placeholder_eg_not_in_table` | full | Obs. 1 |
| 6.4, 7.1-7.3 | RDF serializations, RDF/SPARQL background, standard structure | — | informative | informative background |
| Table 1 | Conformance classes, their parameters and tests | `confClasses`, `conf_tests_partition`, `tests_in_their_class` | full |  |
| Req 1 | SPARQL Protocol | `SparqlSupport`, `SparqlSupport.Req1` | parameter | the four SPARQL documents (query language, protocol, results XML and JSON) define what support means; each is an explicit proposition of the structure and Req 1 is their conjunction |
| Req 2 | Spatial Object Class | `docClasses`, `Term.axioms` | full |  |
| Req 3 | Feature Class | `docClasses`, `feature_geometry_disjoint` | full |  |
| Req 4 | Spatial Object Collection Class | `docClasses`, `featureCollection_members` | full |  |
| Req 5 | Feature Collection Class | `docClasses`, `collections_no_common_member` | full |  |
| Req 6 | Spatial Object Properties | `docSizeProps`, `size_subproperties` | full | Obs. 4, 5 |
| Req 7 | Feature Properties | `docFeatureProps`, `hasDefaultGeometry_consequences` | full | Obs. 24 (no test) |
| Req 8 | Simple Feature Spatial Relations | `table2`, `req8Props`, `req_props_match_tables` | full |  |
| Req 9 | Egenhofer Spatial Relations | `table3`, `req9Props` | full |  |
| Req 10 | RCC8 Spatial Relations | `table4`, `req10Props` | full |  |
| Req 11 | Geometry Class | `docClasses` | full |  |
| Req 12 | Geometry Collection Class | `docClasses` | full | test A.12 dangling, Obs. 24 |
| Req 13 | Geometry Properties | `docGeometryProps`, `DimensionConsistent`, `IsEmptyConsistent`, `IsSimpleConsistent`, `SameResolution` | full | prose conditions of 10.7 as predicates |
| Req 14 | WKT Literal | `parseWkt`, `wktValid`, `LexicalParams` | parameter | IRI prefix ABNF exact; the WKT geometry grammar (ISO 13249) and absolute IRIs (RFC 3987) are the fields `LexicalParams.wktGeometry` and `absoluteIri` (Obs. 13) |
| Req 15 | WKT Literal Default SRS | `wktSrs`, `wkt_examples_srs` | full |  |
| Req 16 | WKT Literal Axis Order | `interpretPair`, `wktPointLonLat`, `wkt_examples_same_point` | parameter | axis order of a CRS is a parameter |
| Req 17 | Empty WKT Literal | `GeomLit.denotesEmpty`, `empty_literals_valid` | full |  |
| Req 18 | asWKT Property | `docSerializationTerms` | full |  |
| Req 19 | asWKT Function | `conversionSigs`, `ConversionLaws` | parameter | conversion by oracle |
| Req 20 | GML Literal | `gmlValid` | parameter | GML schema validity delegated |
| Req 21 | Empty GML Literal | `GeomLit.denotesEmpty` | full |  |
| Req 22 | GML Profile | `GmlImpl`, `GmlImpl.Req22`, `req22_no_gml`, `req22_undocumented` | full | "shall document supported GML profiles": every supported profile of an implementation is in its documented profiles (Abstract test A.25 examines that documentation) |
| Req 23 | asGML Property | `docSerializationTerms` | full | Obs. 5 (untyped in ttl) |
| Req 24 | asGML Function | `conversionSigs`, `ConversionLaws` | parameter |  |
| Req 25 | GeoJSON Literal | `geoJsonValid` | parameter | RFC 7946 validity delegated |
| Req 26 | GeoJSON Literal SRS | `GeomLit.srs`, `geojson_kml_crs84` | full |  |
| Req 27 | Empty GeoJSON Literal | `GeomLit.denotesEmpty` | full | Obs. 15 |
| Req 28 | asGeoJSON Property | `docSerializationTerms` | full |  |
| Req 29 | asGeoJSON Function | `conversionSigs`, `ConversionLaws`, `asGeoJSON_output_crs84` | parameter |  |
| Req 30 | KML Literal | `kmlValid` | parameter | KML schema validity delegated |
| Req 31 | KML Literal SRS | `GeomLit.srs` | full |  |
| Req 32 | Empty KML Literal | `GeomLit.denotesEmpty` | full |  |
| Req 33 | asKML Property | `docSerializationTerms` | full |  |
| Req 34 | asKML Function | `conversionSigs`, `ConversionLaws` | parameter |  |
| Req 35 | DGGS Literal | `parseDggs`, `dggsValid` | parameter | IRI prefix exact; DGGS data and absolute IRIs are the fields `LexicalParams.dggsData` and `absoluteIri` (Obs. 14) |
| Req 36 | Empty DGGS Literal | `GeomLit.denotesEmpty` | full |  |
| Req 37 | asDGGS Property | `docSerializationTerms` | full |  |
| Req 38 | asDGGS Function | `conversionSigs` | parameter |  |
| Req 39 | Non-topological Query Functions (SF) | `nonTopoSigs`, `req39Functions`, `evalCall` | parameter | signatures full; values from oracle |
| Req 40 | Non-topological Query Functions (non-SF) | `req40Functions`, `evalCall` | parameter | unlisted, untested (Obs. 24) |
| Req 41 | SRID Function | `nonTopoSigs`, `ConversionLaws` | parameter |  |
| Req 42 | Spatial Aggregate Functions | `aggregateSigs`, `GeometryOracle.agg` | parameter |  |
| Req 43 | Relate Query Function | `relateWith`, `evalCall`, `sfEquals_is_relate` | parameter | pattern matching full; matrix from oracle (Obs. 18) |
| Req 44 | Simple Features Query Functions | `table6`, `evalTopo` | parameter | Obs. 2, 3 |
| Req 45 | Egenhofer Query Functions | `table7`, `evalTopo` | parameter |  |
| Req 46 | RCC8 Query Functions | `table8`, `evalTopo` | parameter |  |
| Req 47 | Basic Graph Pattern (RDFS entailment) | `EntailmentRegime`, `EntailmentRegime.bgpSolution`, `EntailmentRegime.plain_solution`, `rdfsPartRegime`, `rdfsClosure`, `closure_has_default_geometry` | parameter | the RDFS entailment regime (another specification) is the field `EntailmentRegime.entail`; basic graph pattern solutions are matches on the entailed graph; the six-rule closure with fuel is one instance |
| Req 48 | WKT Geometry Types | `sfHierarchy`, `sfClassIri`, `sf_classes_are_geometries` | full |  |
| Req 49 | GML Geometry Types | `GmlHierarchyConsistent`, `gmlHierarchyGraph`, `gmlHierarchy_in_regime`, `gmlClassIri` | parameter | the GML schema subtype relation (OGC 07-036) is an explicit argument; a hierarchy is consistent when each pair is a schema subtype pair, and its pairs are usable in graph patterns under any entailment regime (Obs. 25) |
| Req 50 | SF Query Transformation Rules | `ruleTable`, `ruleHolds`, `transformation_correct` | full |  |
| Req 51 | Egenhofer Query Transformation Rules | `ruleTable`, `ruleHolds` | full |  |
| Req 52 | RCC8 Query Transformation Rules | `ruleTable`, `ruleHolds` | full |  |
| 8.2 | Classes SpatialObject, Feature, SpatialObjectCollection, FeatureCollection | `docClasses`, `ttlTerms`, `doc_vs_ttl` | full | Obs. 5 |
| 8.3 | Size properties (hasSize ... hasMetricVolume) | `docSizeProps`, `size_subproperties` | full |  |
| 8.3.6/8/10 | Consistency ASK queries | `askPerimeter`, `askArea`, `askVolume`, `ask_examples`, `ask_area_accepts_four` | full | Obs. 17 |
| 8.4 | Feature properties (hasGeometry ... hasSpatialAccuracy) | `docFeatureProps` | full |  |
| 8.4.2 | Two default geometries example | `two_default_geometries_self_disjoint` | full |  |
| 8.4.3-8.4.4 | Bounding box, centroid scope notes | `BoundingBoxesAreEnvelopes`, `CentroidsArePoints` | simplified | "corresponding to" read as equality |
| 9.1-9.4 | Relation families as vocabulary (24 properties) | `docRelationTerms`, `relationNames` | full |  |
| Table 2 | SF relations, DE-9IM | `table2`, `table2_unparsable` | full | Obs. 2 |
| Table 3 | Egenhofer relations | `table3`, `tables_3_to_8_parse` | full |  |
| Table 4 | RCC8 relations | `table4` | full |  |
| Table 2-4 column | "Applies To Geometry Types" | `Reading`, `holdsAll`, `holdsTyped` | simplified | two readings, Obs. 9 |
| Table 5 | Equivalences on closed regions | `table5`, `table5_with_table2`, `table5_with_table6`, `table5_rcc8_vs_eh`, `rcc8_jepd_on_regions` | full | Obs. 6, 7 |
| 9.x | Converse and symmetric relations | `converse_pairs_transpose`, `symmetric_relations_transpose_invariant` | full |  |
| 10.1-10.5 | Rationale, SFA-CA, units, reference systems, parameters | — | informative | informative / no formal content |
| 10.6 | Geometry, GeometryCollection classes | `docClasses` | full |  |
| 10.7 | Geometry properties (dimension ... isSimple, hasSerialization) | `docGeometryProps`, `typing_clashes`, `doc_metric_resolution_unusable` | full | Obs. 4 |
| 10.7 prose | dimension bounds, isEmpty/isSimple agreement, same resolution | `DimensionConsistent`, `IsEmptyConsistent`, `IsSimpleConsistent`, `SameResolution` | full | the conditions of 10.7 are constraints on RDF data; they are translated as predicates over a graph (`DimensionConsistent`, `IsEmptyConsistent`, `IsSimpleConsistent`, `SameResolution`), the form in which a requirement on data is stated |
| 10.8 | Serialization properties and datatypes (5) | `docSerializationTerms`, `serializationProps_eq`, `GeomDT` | full |  |
| 10.8.1 | WKT ABNF, examples | `iriAndWhitespace`, `wkt_example2_parts`, `wkt_needs_separator`, `wkt_newline_separator` | full | Obs. 13 |
| 10.8.5 | DGGS ABNF, example | `parseDggs`, `dggs_example`, `dggs_requires_iri` | parameter | DGGS ABNF and the example exact; the DGGS data is the field `LexicalParams.dggsData` (Obs. 14) |
| 10.9.1 | Function conventions (errors, output format, SRS) | `argsTypeCheck`, `type_error`, `Validity`, `Validity.invalid`, `ErrorsOnInvalid`, `FollowsOutputFormat`, `FollowsOutputSrs`, `wkt_default_vacuous`, `EmptyLaw` | parameter | errors for the five kinds of invalid argument (the type check is exact; validity of a literal, fit of a geometry type, SRS compatibility and unit IRIs are the fields of `Validity`), output format and output SRS of new geometry literals, with the WKT/CRS84 defaults; Obs. 21 |
| 10.9.2-10.9.38 | Non-topological function signatures (38) | `nonTopoSigs`, `allSigs_names_nodup` | full |  |
| 10.9.x | Function meanings (area, buffer, ...) | `GeometryOracle.call`, `AreaZeroLaw`, `multipolygon_area_zero` | parameter | Obs. 16, 22 |
| 10.10 | Aggregate function signatures (6) | `aggregateSigs` | full |  |
| 10.10 | Aggregate meanings | `GeometryOracle.agg` | parameter |  |
| 10.8.x.3 | Conversion function signatures | `conversionSigs` | full |  |
| 11.2 | geof:relate | `relateWith`, `parseCell_equals` | full | Obs. 18 |
| Table 6 | SF query functions | `table6`, `table2_vs_table6`, `table6_intersects_is_touches` | full | Obs. 3, 11 |
| Table 7 | Egenhofer query functions | `table7`, `table3_vs_table7` | full |  |
| Table 8 | RCC8 query functions | `table8`, `table4_vs_table8` | full |  |
| 11.3-11.5 | Function evaluation | `evalTopo`, `evalCall`, `symmetric_functions` | parameter | matrix from oracle |
| 12.2 | RDFS entailment | `rdfsClosure`, `rdfsClosure_superset` | parameter | see Req 47 |
| 12.3 | SF class hierarchy (18 edges) | `sfHierarchy`, `sf_polygon_example` | full |  |
| 12.4 | GML class hierarchy | `gmlClassIri`, `no_link_geometry_collections` | parameter | see Req 49; Obs. 25 |
| 13.2 | RIF rule template (four branches) | `Branch`, `branchPairs`, `ruleHolds`, `rule_one_step` | full |  |
| Tables 9-11 | Rule tables | `ruleTable`, `ruleTables_consistent` | full |  |
| 13.x | Query transformation | `transformedHolds`, `transformation_correct` | full |  |
| 13.5 | Special considerations | `topoExternal`, `unboundPredicate`, `withRulesThenRdfs`, `relations_not_serialization` | full | both alternatives of the unbound-predicate case (`invokeRules` true or false) and both behaviours for rules together with RDFS entailment (`withRulesThenRdfs` or not) are translated |
| Annex A | 55 abstract tests (identifiers, requirement links) | `abstractTests`, `test_ids_mirror_requirements`, `dangling_test_requirements`, `untested_requirements` | simplified | test methods not executed (Obs. 24) |
| Annex B.1 | Function summary table | `tableB1`, `clauses_vs_B1`, `B1_unknown_and_duplicate` | full | Obs. 20 |
| Annex B.2 | Non-topological functions in 1.0 / 1.1 | `tableB2`, `B2_checks` | full | Obs. 19 |
| Annex C.1 | RDF modelling examples | — | informative | Annex C is informative; the RDF modelling examples state no requirement (Obs. 23 notes their prefix error) |
| Annex C.2.1 | Example data | `exGraph`, `verbatim_literals`, `verbatim_literal_A` | full | matrices by hand, `exMatrices` |
| Annex C.2.2.1 | sfContains query | `query_C221` | full |  |
| Annex C.2.2.2 | sfWithin with bounding box | `query_C222` | full |  |
| Annex C.2.2.3 | sfTouches with union | `query_C223` | full | union from oracle |
| Annex C.2.2.4 | Three closest | `query_C224` | simplified | answer set, not order (Obs. 26) |
| Annex C.2.2.5 | Min/max coordinates | — | informative | Annex C is informative; an example query |
| Annex C.2.3.1 | Rule application sfOverlaps | `query_C231_allRows`, `query_C231_typed`, `query_C231_without_rdfs`, `intersects_rule_defect` | full | Obs. 8, 9 |
| Annex D | SHACL shapes (informative) | — | informative | informative |
| Annex E | Alignments (informative) | — | informative | informative |
| Annex F | CQL mapping (informative) | — | informative | informative |
| Annex G | Revision history | — | informative | informative |
| geo.ttl | Released ontology vs document | `ttlTerms`, `doc_vs_ttl`, `ttl_vs_tables`, `ttl_equivalences_sound`, `ttlModelCheck_sound`, `ttl_metric_resolution_usable` | full | Obs. 5, 12 |
| GeoSPARQL 1.0 | Tables 2/6 and B.2 compared with 11-052r4 | `table2v10`, `table6v10`, `v11_changes`, `table5_with_table2v10`, `v10NonTopoFunctions` | simplified | only the DE-9IM tables and function list compared |

## Validation

All expected values are taken from the document (or from geo.ttl / 11-052r4 for the comparisons), never from running the code.

- The 24 relation patterns of Tables 2-4 and Tables 6-8 are parsed from the printed cells; `table2_unparsable` = [sfDisjoint] (the printed ten-character pattern), `tables_3_to_8_parse` holds.
- Consistency between families and tables: `table2_vs_table6` = [sfDisjoint, sfIntersects, sfCrosses]; Table 3 vs 7 and Table 4 vs 8 agree; against 1.0 only sfCrosses differs, and `v11_changes` shows the sfDisjoint and sfIntersects differences are new in 1.1. `intersects_iff_not_disjoint` holds on all 4^9 matrices with the 1.0/Table 2 patterns; `table6_intersects_is_touches` shows the Table 6 intersects cell is the touches cell.
- Table 5 checked on 12 region matrices (8 RCC8 configurations, plus boundary-dimension-0 variants for ec, po, tpp, tppi), which are jointly exhaustive and pairwise disjoint under Table 4 (`rcc8_jepd_on_regions`). RCC8 vs Egenhofer columns agree (`table5_rcc8_vs_eh`). The Simple Features column fails: within/contains at rcc8eq (also with the 1.0 tables), sfDisjoint everywhere (Table 2 cell unparsable), sfIntersects at nine configurations with Table 6.
- Converse pairs are transposes and symmetric relations are transpose-invariant (`converse_pairs_transpose`, `symmetric_relations_transpose_invariant`, `symmetric_functions`).
- The 64 document vocabulary terms are compared with geo.ttl term by term (`doc_vs_ttl`, expected differences listed by hand from both texts); `ttl_vs_tables` = [sfCrosses, sfDisjoint, sfOverlaps]; `ttl_equivalences_sound`.
- The ontology axioms are given a set-theoretic meaning; consequences such as `feature_geometry_disjoint`, `collections_no_common_member`, and that the document's typing of hasMetricSpatialResolution/Accuracy admits no use (`doc_metric_resolution_unusable`) while geo.ttl's does (`ttl_metric_resolution_usable`, by a checked model).
- Literal examples of 10.8.1 and 10.8.5 parse with the stated SRS; the two point examples denote the same location under the stated axis orders (`wkt_examples_same_point`).
- Function signatures (74, no duplicate names) are compared with Annex B.1 and B.2 (`clauses_vs_B1`, `B1_unknown_and_duplicate`, `B2_checks`).
- Requirements 1-52 and abstract tests A.1-A.55 are transcribed; identifiers, class membership and test-requirement links are checked (`dangling_class_members`, `unlisted_requirements` = [40], `untested_requirements` = [7, 40], `dangling_test_requirements` = [12, 38, 39, 40, 41]).
- Annex C.2: queries C.2.2.1-C.2.2.4 give the printed results {B, F}, {D}, {C}, {A, D, E} with an oracle filled with hand-computed matrices for the example rectangles; C.2.3.1 gives the printed {D, DExactGeom, E, EExactGeom} only under the all-rows reading of "Applies To" and only after RDFS entailment; the 8.4.2 two-default-geometries example derives `f1 sfDisjoint f1`.
- The query transformation of Clause 13 is proved correct for every graph (`transformation_correct`) and one rule round is shown sound (`rule_one_step`).
- `#print axioms` on 27 main theorems (scratch file outside the repository) shows only propext, Classical.choice, Quot.sound or no axioms.

## Stated claims not proved

- Table 5's claim that the three families are equivalent "for closed, non-empty regions": disproved for within/contains/disjoint/intersects as printed (see Observations 2, 3, 6), proved for RCC8 vs Egenhofer only on the 12 region matrices, not for all regions.
- 10.9.1 "should follow the literal format / SRS of the first geometry literal input": stated as `FollowsOutputFormat`, not proved (needs the oracle).
- 10.7 prose conditions (dimension bounds, isEmpty/isSimple agreement, same resolution, envelope, centroid is a point): stated as predicates only.
- Requirement 16 axis-order interpretation and all conversion functions (Req 19, 24, 29, 34, 38): laws stated, not provable without real geometry.
- That the Query Rewrite rules applied to fixpoint plus RDFS give the same answers as the transformed query: only one round and the fixed-fuel closure are covered.
- Annex A test methods ("Verify that queries ... return the correct result for a test dataset") are not executable here.

## Observations

1. "except for eg: (http://example.com/), which is used just for examples" (6.3) while the 6.2 table defines `ex:`. Choice: `placeholderPrefixes` keeps both. Narrow.
2. "disjoint geo:sfDisjoint geo:SpatialObject All (FF**FF****)" (9.2, Table 2): ten characters, no valid DE-9IM pattern; 1.0 had FF*FF****. Choice: kept verbatim, unparsable; checks use Table 6 / 1.0. Possible defect in normative text.
3. "geof:sfIntersects(geom1: ogc:geomLiteral, geom2: ogc:geomLiteral): xsd:boolean (FT******* F**T***** F***T****)" (11.3, Table 6): the touches pattern; 1.0 had the intersects pattern. Choice: verbatim; `table6_intersects_wrong`. Possible defect in normative text.
4. "geo:hasMetricSpatialResolution a rdf:Property, owl:ObjectProperty; ... rdfs:range xsd:double" (10.7.5; the same for geo:hasMetricSpatialAccuracy, 10.7.7). Choice: modelled as printed; under OWL DL typing no individual can use them (`doc_metric_resolution_unusable`); geo.ttl fixes it. Possible defect in normative text.
5. Further document vs geo.ttl differences: asGML has no owl type, hasPerimeterLength has no domain, labels differ ("has area in meters" for hasMetricVolume, capitalisation), collection classes lack rdfs:Class, geo:defaultGeometry only in geo.ttl. Choice: both versions kept, differences listed in `doc_vs_ttl`. Narrow (ontology file).
6. "Table 5 summarizes the equivalences ... for closed, non-empty regions" with "within non-tangential proper part + tangential proper part" (9.5): fails for equal regions (T*F**F*** matches the equals matrix, ntpp+tpp does not); already in 1.0. Choice: checked, failure recorded. Possible defect in normative text.
7. Table 5 with the 1.1 tables also fails for sfDisjoint (all configurations) and sfIntersects (nine configurations). Choice: recorded. None (consequence of 2 and 3).
8. geor:sfIntersects uses geof:sfIntersects (13.2); with the Table 6 pattern it does not derive `my:D geo:sfIntersects my:A` in the C.2 data although the polygons overlap (`intersects_rule_defect`). None (consequence of 3).
9. "Applies To Geometry Types" (Tables 2-4) is never defined: restriction or note? The printed C.2.3.1 result contains my:E (a LineString) overlapping my:A (a Polygon), outside "A/A, P/P, L/L". Choice: two readings; the printed result needs the all-rows reading. Narrow (ambiguity).
10. "equals geo:sfEquals geo:SpatialObject All (TFFFTFFFT)" (Table 2): a point equal to itself has an empty boundary, so the pattern fails (`equals_fails_for_points`); inherited from 1.0. Possible defect in normative text.
11. "(T*T***T**) for P/L, P/A, L/A; (0********) for L/L" (Table 2) vs "0*T***T**" for L/L in Table 6: differ in general, agree on realisable line pairs (`crosses_LL_agree`). Narrow.
12. geo.ttl skos:definition patterns: sfCrosses "T*T******", sfOverlaps without the L/L row, and "^" used to join alternative rows. Choice: compared in `ttl_vs_tables`. Narrow (ontology file).
13. "wktLiteral ::= opt-iri-and-whitespace geometry-data" but the ABNF defines "opt-iri-and-space = "<" IRI ">" LWSP / """, and "LWSP, is one or more white space characters, as defined in IETF5234" whereas RFC 5234 LWSP allows zero (10.8.1.1). Choice: one or more. Narrow (ambiguity).
14. "dggsLiteral ::= iri-and-whitespace dggs-geomety-data" (10.8.5.1): typo; the second ABNF of Req 36 does not match; "geof:asDGGS (...): geo:DggsLiteral" (10.8.5.3) names a non-existent datatype (geo:dggsLiteral). Choice: read as intended. Narrow.
15. "An empty RDFS Literal of type geo:geoJSONLiteral shall be interpreted as an empty Geometry, i.e. {"geometry": null} in GeoJSON" (Req 27): that object is not a GeoJSON geometry. Choice: `denotesEmpty` on the empty string. Narrow.
16. "For non-areal geometries the result is equivalent to geof:hasLength" (10.9.33; no such function, geo:hasLength is a property) and "geof:area (geom: ogc:geomLiteral, units: xsd:anyURI): rdf:Resource" (10.9.3). Choice: read as geof:length and xsd:double. Possible defect in normative text.
17. "the geo:dimension property's range value must be the literal integer 2 or 3" with query "FILTER (?d < 2)" (8.3.6, 8.3.8): dimension 4 passes (`ask_area_accepts_four`). Narrow.
18. "pattern-matrix represents a DE-9IM intersection pattern consisting of T (true) and F (false) values" (11.2) while Tables 2-8 use *, 0, 1, 2. Choice: full alphabet (`relateWith`), T/F-only variant `relateWithTF`. Narrow.
19. Annex B.2 lists "perimeterLength" (no such function), marks asWKT as present in 1.0, and omits boundingCircle, metricBuffer, centroid, concaveHull, metricPerimeter. Choice: `B2_checks`. Possible defect in normative text (Annex B is normative).
20. Annex B.1 contradicts the clause signatures for 13 functions (e.g. dimension, distance, relate output; geometryN, length, perimeter inputs/outputs), omits boundingCircle, metricBuffer, centroid, concaveHull, rcc8dc, rcc8ec, lists unknown rcc8dcc/rcc8ecc and getSRID twice. Choice: clauses win; `clauses_vs_B1`. Possible defect in normative text.
21. "If no geometry literal input parameter is present, a WKT literal" (10.9.1): every geometry-returning function has a geometry input, so the rule never applies (`wkt_default_vacuous`). Narrow.
22. "Must return zero for all geometry types other than Polygon" (10.9.2, 10.9.3): read literally a MultiPolygon has area zero (`multipolygon_area_zero`). Possible defect in normative text.
23. "PREFIX geof: <http://www.opengis.net/def/geosparql/function>" (C.2.2.4) lacks the trailing "/"; C.1 uses an undeclared "go:" prefix (`^^go:gmlLiteral`). Narrow (example).
24. Requirements class 2 lists "/req/geometry-extension/feature-properties" (not a requirement; Req 7 is /req/core/feature-properties), the DGGS class lists four undefined identifiers, Req 40 is in no class and has no test, Req 7 has no test, A.12 and A.38-A.41 name undefined requirements, and A.42 (Req 35, DGGS literal) describes a test of empty literals. Choice: transcribed, checked. Possible defect in normative text (Annex A is normative).
25. "rdfs:subClassOf gml:SurfacePatch" for gml:Polygon (12.4 example) looks doubtful against GML 3.2 (Polygon is a Surface, not a SurfacePatch); not checked against the GML schema. Narrow (example).
26. C.2.2.4 prints the order my:A, my:D, my:E; with geodesic distances from C, E (about 9.2 km) is nearer than D (about 11.1 km). Choice: compare the answer set only. Narrow (example).
27. "Figure 1 — Requirements Class Dependency Graph" (Clause 2) is an image only. Choice: dependency graph is a parameter. None.
