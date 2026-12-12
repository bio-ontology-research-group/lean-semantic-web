import Owl2Verify.SemWeb.Full.GeoSparql.Basic
import Owl2Verify.SemWeb.Full.GeoSparql.Relations
import Owl2Verify.SemWeb.Full.GeoSparql.Vocab
import Owl2Verify.SemWeb.Full.GeoSparql.Literals
import Owl2Verify.SemWeb.Full.GeoSparql.Functions
import Owl2Verify.SemWeb.Full.GeoSparql.Requirements
import Owl2Verify.SemWeb.Full.GeoSparql.Rewrite
import Owl2Verify.SemWeb.Full.GeoSparql.Examples
/-!
# OGC GeoSPARQL 1.1 (OGC 22-047r1, approved standard, published 2024-01-29): full Lean translation

Namespace `Owl2Verify.SemWeb.Full.GeoSparql`.  Parts:

* `GeoSparql.Basic`: namespaces (6.2, 6.3), the DE-9IM pattern alphabet, matrices, multi-row
  patterns, the table-cell parser, `geof:relate` (11.2);
* `GeoSparql.Relations`: Tables 2-8 verbatim (relation properties and query functions of the Simple
  Features, Egenhofer and RCC8 families), the "Applies To" readings, Table 5, and the consistency
  checks between the families, the ontology file and GeoSPARQL 1.0;
* `GeoSparql.Vocab`: the ontology (8.2-8.4, 9, 10.6-10.8) as printed and as released (`geo.ttl`),
  the Simple Features class hierarchy (12.3.1), the meaning of the axiom forms and consequences;
* `GeoSparql.Literals`: the five geometry literal datatypes, the WKT and DGGS ABNF, default and fixed
  spatial reference systems, empty literals, axis order (10.8);
* `GeoSparql.Functions`: all function signatures (10.8.x.3, 10.9, 10.10, 11), Annex B.1 and B.2,
  the geometry oracle, evaluation with the 10.9.1 error rules, the stated laws;
* `GeoSparql.Requirements`: Requirements 1-52, requirements classes, Table 1, Annex A;
* `GeoSparql.Rewrite`: RDFS entailment (12), the RIF rule template and Tables 9-11 (13), the query
  transformation and its correctness, 13.5;
* `GeoSparql.Examples`: Annex C.2 queries and rule application, and the 8.4.2 example, checked.

Geometry is never computed: the DE-9IM matrix of two geometries and all non-topological functions
come from an oracle (`GeometryOracle`).  The coverage table is `audit/semweb/coverage/geosparql.md`.
-/
