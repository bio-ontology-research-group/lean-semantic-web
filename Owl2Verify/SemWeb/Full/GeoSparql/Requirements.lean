import Owl2Verify.SemWeb.Full.GeoSparql.Functions
/-!
# OGC GeoSPARQL 1.1: requirements, requirements classes, conformance classes (Clause 2, Annex A)

The 52 numbered requirements (identifier, title, statement verbatim), the requirements classes as
listed in the document, Table 1 (conformance classes and their parameters), and the 55 abstract
tests of Annex A with the requirement each one names.  Most requirements say that a term "shall be
allowed in SPARQL graph patterns" or that a function "shall be supported"; their formal content is
the vocabulary (`Vocab.lean`) and the function definitions (`Functions.lean`), linked here by
`reqFormalContent`.  The abstract tests are prose ("Verify that queries involving ... return the
correct result for a test dataset") and have no further formal content.

Checks: every reference between requirements, requirements classes and tests is resolved, and the
dangling ones are listed.
-/
namespace Owl2Verify.SemWeb.Full.GeoSparql

/-- The requirements classes (and conformance classes) by their identifier segment. -/
inductive ReqCls where
  | core | topologyVocab | geometryExt | geometryExtDggs | geometryTopology | rdfsEntailment
  | queryRewrite
  deriving DecidableEq, Repr

def ReqCls.segment : ReqCls → String
  | .core => "core" | .topologyVocab => "topology-vocab-extension"
  | .geometryExt => "geometry-extension" | .geometryExtDggs => "geometry-extension-dggs"
  | .geometryTopology => "geometry-topology-extension"
  | .rdfsEntailment => "rdfs-entailment-extension" | .queryRewrite => "query-rewrite-extension"

/-- A requirement or test identifier `/req/<class>/<name>` (or `/conf/<class>/<name>`), stored
by parts (the comparison of long strings with common prefixes is too costly for `decide`). -/
structure RId where
  cls : ReqCls
  lname : String
  deriving DecidableEq, Repr

def RId.req (r : RId) : String := "/req/" ++ r.cls.segment ++ "/" ++ r.lname
def RId.conf (r : RId) : String := "/conf/" ++ r.cls.segment ++ "/" ++ r.lname

/-- A requirement: number, identifier (relative to the versioned namespace, Clause 2), title,
statement. -/
structure Requirement where
  num : Nat
  id : RId
  title : String
  statement : String
  deriving Repr

/-- Requirements 1-52, verbatim (statements joined to one line). -/
def requirements : List Requirement :=
  [
    ⟨1, ⟨.core, "sparql-protocol"⟩, "SPARQL Protocol",
      "Implementations shall support the SPARQL Query Language for RDF SPARQL, the SPARQL Protocol SPARQLPROT and the SPARQL Query Results XML SPARQLRESX and JSON SPARQLRESJ Formats."⟩,
    ⟨2, ⟨.core, "spatial-object-class"⟩, "Spatial Object Class",
      "Implementations shall allow the RDFS class geo:SpatialObject to be used in SPARQL graph patterns."⟩,
    ⟨3, ⟨.core, "feature-class"⟩, "Feature Class",
      "Implementations shall allow the RDFS class geo:Feature to be used in SPARQL graph patterns."⟩,
    ⟨4, ⟨.core, "spatial-object-collection-class"⟩, "Spatial Object Collection Class",
      "Implementations shall allow the RDFS class geo:SpatialObjectCollection to be used in SPARQL graph patterns."⟩,
    ⟨5, ⟨.core, "feature-collection-class"⟩, "Feature Collection Class",
      "Implementations shall allow the RDFS class geo:FeatureCollection to be used in SPARQL graph patterns."⟩,
    ⟨6, ⟨.core, "spatial-object-properties"⟩, "Spatial Object Properties",
      "Implementations shall allow the properties geo:hasSize, geo:hasMetricSize, geo:hasLength, geo:hasMetricLength, geo:hasPerimeterLength, geo:hasMetricPerimeterLength, geo:hasArea, geo:hasMetricArea, geo:hasVolume and geo:hasMetricVolume to be used in SPARQL graph patterns."⟩,
    ⟨7, ⟨.core, "feature-properties"⟩, "Feature Properties",
      "Implementations shall allow the properties geo:hasGeometry, geo:hasDefaultGeometry, geo:hasCentroid and geo:hasBoundingBox to be used in SPARQL graph patterns."⟩,
    ⟨8, ⟨.topologyVocab, "sf-spatial-relations"⟩, "Simple Feature Spatial Relations",
      "Implementations shall allow the properties geo:sfEquals, geo:sfDisjoint, geo:sfIntersects, geo:sfTouches, geo:sfCrosses, geo:sfWithin, geo:sfContains and geo:sfOverlaps to be used in SPARQL graph patterns."⟩,
    ⟨9, ⟨.topologyVocab, "eh-spatial-relations"⟩, "Egenhofer Spatial Relations",
      "Implementations shall allow the properties geo:ehEquals, geo:ehDisjoint, geo:ehMeet, geo:ehOverlap, geo:ehCovers, geo:ehCoveredBy, geo:ehInside and geo:ehContains to be used in SPARQL graph patterns."⟩,
    ⟨10, ⟨.topologyVocab, "rcc8-spatial-relations"⟩, "RCC8 Spatial Relations",
      "Implementations shall allow the properties geo:rcc8eq, geo:rcc8dc, geo:rcc8ec, geo:rcc8po, geo:rcc8tppi, geo:rcc8tpp, geo:rcc8ntpp, geo:rcc8ntppi to be used in SPARQL graph patterns."⟩,
    ⟨11, ⟨.geometryExt, "geometry-class"⟩, "Geometry Class",
      "Implementations shall allow the RDFS class geo:Geometry to be used in SPARQL graph patterns."⟩,
    ⟨12, ⟨.geometryExt, "geometry-collection-class"⟩, "Geometry Collection Class",
      "Implementations shall allow the RDFS class geo:GeometryCollection to be used in SPARQL graph patterns."⟩,
    ⟨13, ⟨.geometryExt, "geometry-properties"⟩, "Geometry Properties",
      "Implementations shall allow the properties geo:dimension, geo:coordinateDimension, geo:spatialDimension, geo:hasSpatialResolution, geo:hasMetricSpatialResolution, geo:hasSpatialAccuracy, geo:hasMetricSpatialAccuracy, geo:isEmpty, geo:isSimple and geo:hasSerialization to be used in SPARQL graph patterns."⟩,
    ⟨14, ⟨.geometryExt, "wkt-literal"⟩, "WKT Literal",
      "All RDFS Literals of type geo:wktLiteral shall consist of an optional IRI identifying the coordinate reference system and a required Well Known Text (WKT) description of a geometric value. Valid geo:wktLiteral instances are formed by either a WKT string as defined in ISO13249 or by concatenating a valid absolute IRI, as defined in [IETF3987], enclosed in angled brackets (< & >) followed by whitespace as a separator, and a WKT string as defined in ISO13249."⟩,
    ⟨15, ⟨.geometryExt, "wkt-literal-default-srs"⟩, "WKT Literal Default SRS",
      "The IRI <http://www.opengis.net/def/crs/OGC/1.3/CRS84> shall be assumed as the spatial reference system for geo:wktLiteral instances that do not specify an explicit spatial reference system IRI."⟩,
    ⟨16, ⟨.geometryExt, "wkt-axis-order"⟩, "WKT Literal Axis Order",
      "Coordinate tuples within geo:wktLiteral shall be interpreted using the axis order defined in the spatial reference system used."⟩,
    ⟨17, ⟨.geometryExt, "wkt-literal-empty"⟩, "Empty WKT Literal",
      "An empty RDFS Literal of type geo:wktLiteral shall be interpreted as an empty Geometry."⟩,
    ⟨18, ⟨.geometryExt, "geometry-as-wkt-literal"⟩, "asWKT Property",
      "Implementations shall allow the RDF property geo:asWKT to be used in SPARQL graph patterns. geo:asWKT a rdf:Property, owl:DatatypeProperty ; rdfs:subPropertyOf geo:hasSerialization ; rdfs:isDefinedBy geo: ; skos:prefLabel \"as WKT\"@en ; skos:definition \"The WKT serialization of a Geometry.\"@en ; rdfs:domain geo:Geometry ; rdfs:range geo:wktLiteral ; ."⟩,
    ⟨19, ⟨.geometryExt, "asWKT-function"⟩, "asWKT Function",
      "Implementations shall support geof:asWKT as a SPARQL extension function."⟩,
    ⟨20, ⟨.geometryExt, "gml-literal"⟩, "GML Literal",
      "All geo:gmlLiteral instances shall consist of a valid element from the GML schema that implements a subtype of GM_Object as defined in OGC07-036."⟩,
    ⟨21, ⟨.geometryExt, "gml-literal-empty"⟩, "Empty GML Literal",
      "An empty geo:gmlLiteral shall be interpreted as an empty Geometry."⟩,
    ⟨22, ⟨.geometryExt, "gml-profile"⟩, "GML Profile",
      "Implementations shall document supported GML profiles."⟩,
    ⟨23, ⟨.geometryExt, "geometry-as-gml-literal"⟩, "asGML Property",
      "Implementations shall allow the RDF property geo:asGML to be used in SPARQL graph patterns. geo:asGML a rdf:Property ; rdfs:subPropertyOf geo:hasSerialization ; rdfs:isDefinedBy geo: ; skos:prefLabel \"as GML\"@en ; skos:definition \"The GML serialization of a Geometry.\"@en ; rdfs:domain geo:Geometry ; rdfs:range geo:gmlLiteral ; ."⟩,
    ⟨24, ⟨.geometryExt, "asGML-function"⟩, "asGML Function",
      "Implementations shall support geof:asGML as a SPARQL extension function."⟩,
    ⟨25, ⟨.geometryExt, "geojson-literal"⟩, "GeoJSON Literal",
      "All geo:geoJSONLiteral instances shall consist of the Geometry objects as defined in the GeoJSON specification GEOJSON."⟩,
    ⟨26, ⟨.geometryExt, "geojson-literal-srs"⟩, "GeoJSON Literal SRS",
      "RDFS Literals of type geo:geoJSONLiteral do not contain a SRS definition. All literals of this type shall, according to the GeoJSON specification, be encoded only in, and be assumed to use, the WGS84 geodetic longitude-latitude spatial reference system (http://www.opengis.net/def/crs/OGC/1.3/CRS84)."⟩,
    ⟨27, ⟨.geometryExt, "geojson-literal-empty"⟩, "Empty GeoJSON Literal",
      "An empty RDFS Literal of type geo:geoJSONLiteral shall be interpreted as an empty Geometry, i.e. {\"geometry\": null} in GeoJSON ."⟩,
    ⟨28, ⟨.geometryExt, "geometry-as-geojson-literal"⟩, "asGeoJSON Property",
      "Implementations shall allow the RDF property geo:asGeoJSON to be used in SPARQL graph patterns. geo:asGeoJSON a rdf:Property, owl:DatatypeProperty ; rdfs:subPropertyOf geo:hasSerialization ; rdfs:isDefinedBy geo: ; skos:prefLabel \"as GeoJSON\"@en ; skos:definition \"The GeoJSON serialization of a Geometry.\"@en ; rdfs:domain geo:Geometry ; rdfs:range geo:geoJSONLiteral ; ."⟩,
    ⟨29, ⟨.geometryExt, "asGeoJSON-function"⟩, "asGeoJSON Function",
      "Implementations shall support geof:asGeoJSON as a SPARQL extension function."⟩,
    ⟨30, ⟨.geometryExt, "kml-literal"⟩, "KML Literal",
      "All geo:kmlLiteral instances shall consist of the Geometry objects as defined in the KML specification [OGCKML]."⟩,
    ⟨31, ⟨.geometryExt, "kml-literal-srs"⟩, "KML Literal SRS",
      "RDFS Literals of type geo:kmlLiteral do not contain a SRS definition. All literals of this type shall according to the KML specification only be encoded in and assumed to use the WGS84 geodetic longitude-latitude spatial reference system (http://www.opengis.net/def/crs/OGC/1.3/CRS84)."⟩,
    ⟨32, ⟨.geometryExt, "kml-literal-empty"⟩, "Empty KML Literal",
      "An empty RDFS Literal of type geo:kmlLiteral shall be interpreted as an empty Geometry."⟩,
    ⟨33, ⟨.geometryExt, "geometry-as-kml-literal"⟩, "asKML Property",
      "Implementations shall allow the RDF property geo:asKML to be used in SPARQL graph patterns."⟩,
    ⟨34, ⟨.geometryExt, "asKML-function"⟩, "asKML Function",
      "Implementations shall support geof:asKML as a SPARQL extension function."⟩,
    ⟨35, ⟨.geometryExtDggs, "dggs-literal"⟩, "DGGS Literal",
      "All RDFS Literals of type geo:dggsLiteral shall consist of an IRI identifying the specific DGGS and a representation of the DGGS geometry data. The IRI shall be enclosed in angled brackets (< & >) followed by whitespace as a separator, and then the DGGS geometry data, formulated according to the identified DGGS."⟩,
    ⟨36, ⟨.geometryExtDggs, "dggs-literal-empty"⟩, "Empty DGGS Literal",
      "An empty RDFS Literal of type geo:dggsLiteral, shall be interpreted as an empty geo:Geometry."⟩,
    ⟨37, ⟨.geometryExtDggs, "geometry-as-dggs-literal"⟩, "asDGGS Property",
      "Implementations shall allow the RDF property geo:asDGGS to be used in SPARQL graph patterns. geo:asDGGS a rdf:Property, owl:DatatypeProperty ; rdfs:subPropertyOf geo:hasSerialization ; rdfs:isDefinedBy geo: ; skos:prefLabel \"as DGGS\"@en ; skos:definition \"A DGGS serialization of a Geometry.\"@en ; rdfs:domain geo:Geometry ; rdfs:range geo:dggsLiteral ; ."⟩,
    ⟨38, ⟨.geometryExtDggs, "asDGGS-function"⟩, "asDGGS Function",
      "Implementations shall support geof:asDGGS as a SPARQL extension function."⟩,
    ⟨39, ⟨.geometryExt, "query-functions"⟩, "Non-topological Query Functions (Simple Features)",
      "Implementations shall support the functions geof:boundary geof:boundingCircle, geof:metricBuffer, geof:buffer, geof:centroid, geof:convexHull, geof:concaveHull, geof:coordinateDimension, geof:difference, geof:dimension, geof:metricDistance, geof:distance, geof:envelope, geof:geometryType, geof:intersection, geof:is3D, geof:isEmpty, geof:isMeasured, geof:isSimple, geof:spatialDimension, geof:symDifference, geof:transform and geof:union as SPARQL extension functions, consistent with definitions of these functions in Simple Features [OGCSFACA] ISO 19125-1, for non-DGGS geometry literals."⟩,
    ⟨40, ⟨.geometryExt, "query-functions-non-sf"⟩, "Non-topological Query Functions (Non Simple Features)",
      "Implementations shall support the functions geof:metricLength, geof:length, geof:metricPerimeter, geof:perimeter, geof:metricArea, geof:area, geof:geometryN, geof:maxX, geof:maxY, geof:maxZ, geof:minX, geof:minY, geof:minZ and geof:numGeometries as SPARQL extension functions which are defined in this standard, for non-DGGS geometry literals."⟩,
    ⟨41, ⟨.geometryExt, "srid-function"⟩, "SRID Function",
      "Implementations shall support geof:getSRID as a SPARQL extension function."⟩,
    ⟨42, ⟨.geometryExt, "sa-functions"⟩, "Spatial Aggregate Functions",
      "Implementations shall support geof:aggBoundingBox, geof:aggBoundingCircle, geof:aggCentroid, geof:aggConcaveHull, geof:aggConvexHull and geof:aggUnion as a SPARQL extension functions."⟩,
    ⟨43, ⟨.geometryTopology, "relate-query-function"⟩, "Relate Query Function",
      "Implementations shall support geof:relate as a SPARQL extension function, consistent with the relate operator defined in Simple Features [OGCSFACA] ISO 19125-1. geof:relate (geom1: ogc:geomLiteral, geom2: ogc:geomLiteral, pattern-matrix: xsd:string): xsd:boolean"⟩,
    ⟨44, ⟨.geometryTopology, "sf-query-functions"⟩, "Simple Features Query Functions",
      "Implementations shall support geof:sfEquals, geof:sfDisjoint, geof:sfIntersects, geof:sfTouches, geof:sfCrosses, geof:sfWithin, geof:sfContains and geof:sfOverlaps as SPARQL extension functions, consistent with their corresponding DE-9IM intersection patterns, as defined by Simple Features [OGCSFACA] ISO 19125-1."⟩,
    ⟨45, ⟨.geometryTopology, "eh-query-functions"⟩, "Egenhofer Query Functions",
      "Implementations shall support geof:ehEquals, geof:ehDisjoint, geof:ehMeet, geof:ehOverlap, geof:ehCovers, geof:ehCoveredBy, geof:ehInside and geof:ehContains as SPARQL extension functions, consistent with their corresponding DE-9IM intersection patterns, as defined by Simple Features [OGCSFACA] ISO 19125-1."⟩,
    ⟨46, ⟨.geometryTopology, "rcc8-query-functions"⟩, "RCC8 Query Functions",
      "Implementations shall support geof:rcc8eq, geof:rcc8dc, geof:rcc8ec, geof:rcc8po, geof:rcc8tppi, geof:rcc8tpp, geof:rcc8ntpp and geof:rcc8ntppi as SPARQL extension functions, consistent with their corresponding DE-9IM intersection patterns, as defined by Simple Features [OGCSFACA] ISO 19125-1."⟩,
    ⟨47, ⟨.rdfsEntailment, "bgp-rdfs-ent"⟩, "Basic Graph Pattern",
      "Basic graph pattern matching shall use the semantics defined by the RDFS Entailment Regime SPARQLENT."⟩,
    ⟨48, ⟨.rdfsEntailment, "wkt-geometry-types"⟩, "WKT Geometry Types",
      "Implementations shall support graph patterns involving terms from an RDFS/OWL class hierarchy of geometry types consistent with the one in the specified version of Simple Features [OGCSFACA] ISO 19125-1."⟩,
    ⟨49, ⟨.rdfsEntailment, "gml-geometry-types"⟩, "GML Geometry Types",
      "Implementations shall support graph patterns involving terms from an RDFS/OWL class hierarchy of geometry types consistent with the GML schema that implements GM_Object using the specified version of GML OGC07-036."⟩,
    ⟨50, ⟨.queryRewrite, "sf-query-rewrite"⟩, "Simple Features Query Transformation Rules",
      "Basic graph pattern matching shall use the semantics defined by the RIF Core Entailment Regime SPARQLENT for the RIF rules RIFCORE geor:sfEquals, geor:sfDisjoint, geor:sfIntersects, geor:sfTouches, geor:sfCrosses, geor:sfWithin, geor:sfContains and geor:sfOverlaps."⟩,
    ⟨51, ⟨.queryRewrite, "eh-query-rewrite"⟩, "Egenhofer Query Transformation Rules",
      "Basic graph pattern matching shall use the semantics defined by the RIF Core Entailment Regime SPARQLENT for the RIF rules RIFCORE geor:ehEquals, geor:ehDisjoint, geor:ehMeet, geor:ehOverlap, geor:ehCovers, geor:ehCoveredBy, geor:ehInside and geor:ehContains."⟩,
    ⟨52, ⟨.queryRewrite, "rcc8-query-rewrite"⟩, "RCC8 Query Transformation Rules",
      "Basic graph pattern matching shall use the semantics defined by the RIF Core Entailment Regime SPARQLENT for the RIF rules RIFCORE geor:rcc8eq, geor:rcc8dc, geor:rcc8ec, geor:rcc8po, geor:rcc8tppi, geor:rcc8tpp, geor:rcc8ntpp and geor:rcc8ntppi."⟩

  ]

theorem requirements_count : requirements.length = 52 ∧
    requirements.map (·.num) = List.range' 1 52 := by decide

theorem requirement_ids_nodup : (requirements.map (·.id)).Nodup := by decide

def isReq (id : RId) : Bool := requirements.any (·.id == id)

/-! ## Requirements classes (as listed) -/

/-- A requirements class and the requirement identifiers it lists.  The Core and RDFS Entailment
classes print no requirement list; their members are taken from the identifier (`listed :=
false`). -/
structure ReqClass where
  cls : ReqCls
  members : List RId
  listed : Bool
  deriving Repr

def ids (c : ReqCls) (l : List String) : List RId := l.map (RId.mk c)

def reqClasses : List ReqClass :=
  [ ⟨.core, (requirements.filter (·.id.cls == .core)).map (·.id), false⟩,
    ⟨.topologyVocab, ids .topologyVocab
      ["sf-spatial-relations", "eh-spatial-relations", "rcc8-spatial-relations"], true⟩,
    ⟨.geometryExt, ids .geometryExt
      ["geometry-class", "geometry-collection-class", "feature-properties", "geometry-properties",
       "query-functions", "srid-function", "sa-functions", "wkt-literal", "wkt-literal-default-srs",
       "wkt-axis-order", "wkt-literal-empty", "geometry-as-wkt-literal", "asWKT-function",
       "gml-literal", "gml-literal-empty", "gml-profile", "geometry-as-gml-literal", "asGML-function",
       "geojson-literal", "geojson-literal-srs", "geojson-literal-empty",
       "geometry-as-geojson-literal", "asGeoJSON-function", "kml-literal", "kml-literal-srs",
       "kml-literal-empty", "geometry-as-kml-literal", "asKML-function"], true⟩,
    ⟨.geometryExtDggs, ids .geometryExtDggs
      ["query-functions", "query-functions-non-sf", "srid-function", "sa-functions", "dggs-literal",
       "dggs-literal-empty", "geometry-as-dggs-literal", "asDGGS-function"], true⟩,
    ⟨.geometryTopology, ids .geometryTopology
      ["relate-query-function", "sf-query-functions", "eh-query-functions", "rcc8-query-functions"],
      true⟩,
    ⟨.rdfsEntailment, (requirements.filter (·.id.cls == .rdfsEntailment)).map (·.id), false⟩,
    ⟨.queryRewrite, ids .queryRewrite ["sf-query-rewrite", "eh-query-rewrite", "rcc8-query-rewrite"],
      true⟩ ]

/-- Listed members that are not the identifier of any requirement (Observation 24). -/
theorem dangling_class_members :
    ((reqClasses.flatMap (·.members)).filter (fun m => !isReq m)).map RId.req =
      [ "/req/geometry-extension/feature-properties",
        "/req/geometry-extension-dggs/query-functions",
        "/req/geometry-extension-dggs/query-functions-non-sf",
        "/req/geometry-extension-dggs/srid-function",
        "/req/geometry-extension-dggs/sa-functions" ] := by decide

/-- Requirements that no requirements class lists: Requirement 40 (non-Simple-Features query
functions, identifier `/req/geometry-extension/query-functions-non-sf`). -/
theorem unlisted_requirements :
    (requirements.filter fun r => !(reqClasses.any (·.members.contains r.id))).map (·.num) = [40] := by
  decide

/-- Requirement 7 has a Core identifier, but the Geometry Extension lists a
`/req/geometry-extension/feature-properties` instead. -/
theorem req7_id : (requirements.find? (·.num == 7)).map (·.id.req) = some "/req/core/feature-properties" := by
  decide

/-! ## Table 1 — Conformance Classes, and the parameters -/

/-- The parameters of the parameterised classes (9.1, 10.5, 11.1, 12.1, 13.1). -/
inductive Param where
  | relationFamily | serialization | version
  deriving DecidableEq, Repr

/-- A conformance class: Table 1 row (name, parameters, identifier) and its abstract tests (Annex
A). -/
structure ConfClass where
  name : String
  params : List Param
  cls : ReqCls
  tests : List Nat
  deriving Repr

def confClasses : List ConfClass :=
  [ ⟨"Core", [], .core, List.range' 1 6⟩,
    ⟨"Topology Vocabulary Extension", [.relationFamily], .topologyVocab, List.range' 7 3⟩,
    ⟨"Geometry Extension", [.serialization, .version], .geometryExt, List.range' 10 28⟩,
    ⟨"Geometry Extension — DGGS", [], .geometryExtDggs, List.range' 38 8⟩,
    ⟨"Geometry Topology Extension", [.serialization, .version, .relationFamily], .geometryTopology,
      List.range' 46 4⟩,
    ⟨"RDFS Entailment Extension", [.serialization, .version, .relationFamily], .rdfsEntailment,
      List.range' 50 3⟩,
    ⟨"Query Rewrite Extension", [.serialization, .version, .relationFamily], .queryRewrite,
      List.range' 53 3⟩ ]

/-- An abstract test: number (A.n), identifier, the requirement it names (as printed). -/
structure AbstractTest where
  num : Nat
  id : RId
  requirement : RId
  deriving Repr

def abstractTests : List AbstractTest :=
  [
    ⟨1, ⟨.core, "sparql-protocol"⟩, ⟨.core, "sparql-protocol"⟩⟩,
    ⟨2, ⟨.core, "spatial-object-class"⟩, ⟨.core, "spatial-object-class"⟩⟩,
    ⟨3, ⟨.core, "feature-class"⟩, ⟨.core, "feature-class"⟩⟩,
    ⟨4, ⟨.core, "spatial-object-collection-class"⟩, ⟨.core, "spatial-object-collection-class"⟩⟩,
    ⟨5, ⟨.core, "feature-collection-class"⟩, ⟨.core, "feature-collection-class"⟩⟩,
    ⟨6, ⟨.core, "spatial-object-properties"⟩, ⟨.core, "spatial-object-properties"⟩⟩,
    ⟨7, ⟨.topologyVocab, "sf-spatial-relations"⟩, ⟨.topologyVocab, "sf-spatial-relations"⟩⟩,
    ⟨8, ⟨.topologyVocab, "eh-spatial-relations"⟩, ⟨.topologyVocab, "eh-spatial-relations"⟩⟩,
    ⟨9, ⟨.topologyVocab, "rcc8-spatial-relations"⟩, ⟨.topologyVocab, "rcc8-spatial-relations"⟩⟩,
    ⟨10, ⟨.geometryExt, "geometry-class"⟩, ⟨.geometryExt, "geometry-class"⟩⟩,
    ⟨11, ⟨.geometryExt, "geometry-collection-class"⟩, ⟨.geometryExt, "geometry-collection-class"⟩⟩,
    ⟨12, ⟨.geometryExt, "feature-properties"⟩, ⟨.geometryExt, "feature-properties"⟩⟩,
    ⟨13, ⟨.geometryExt, "geometry-properties"⟩, ⟨.geometryExt, "geometry-properties"⟩⟩,
    ⟨14, ⟨.geometryExt, "query-functions"⟩, ⟨.geometryExt, "query-functions"⟩⟩,
    ⟨15, ⟨.geometryExt, "srid-function"⟩, ⟨.geometryExt, "srid-function"⟩⟩,
    ⟨16, ⟨.geometryExt, "sa-functions"⟩, ⟨.geometryExt, "sa-functions"⟩⟩,
    ⟨17, ⟨.geometryExt, "wkt-literal"⟩, ⟨.geometryExt, "wkt-literal"⟩⟩,
    ⟨18, ⟨.geometryExt, "wkt-literal-default-srs"⟩, ⟨.geometryExt, "wkt-literal-default-srs"⟩⟩,
    ⟨19, ⟨.geometryExt, "wkt-axis-order"⟩, ⟨.geometryExt, "wkt-axis-order"⟩⟩,
    ⟨20, ⟨.geometryExt, "wkt-literal-empty"⟩, ⟨.geometryExt, "wkt-literal-empty"⟩⟩,
    ⟨21, ⟨.geometryExt, "geometry-as-wkt-literal"⟩, ⟨.geometryExt, "geometry-as-wkt-literal"⟩⟩,
    ⟨22, ⟨.geometryExt, "asWKT-function"⟩, ⟨.geometryExt, "asWKT-function"⟩⟩,
    ⟨23, ⟨.geometryExt, "gml-literal"⟩, ⟨.geometryExt, "gml-literal"⟩⟩,
    ⟨24, ⟨.geometryExt, "gml-literal-empty"⟩, ⟨.geometryExt, "gml-literal-empty"⟩⟩,
    ⟨25, ⟨.geometryExt, "gml-profile"⟩, ⟨.geometryExt, "gml-profile"⟩⟩,
    ⟨26, ⟨.geometryExt, "geometry-as-gml-literal"⟩, ⟨.geometryExt, "geometry-as-gml-literal"⟩⟩,
    ⟨27, ⟨.geometryExt, "asGML-function"⟩, ⟨.geometryExt, "asGML-function"⟩⟩,
    ⟨28, ⟨.geometryExt, "geojson-literal"⟩, ⟨.geometryExt, "geojson-literal"⟩⟩,
    ⟨29, ⟨.geometryExt, "geojson-literal-srs"⟩, ⟨.geometryExt, "geojson-literal-srs"⟩⟩,
    ⟨30, ⟨.geometryExt, "geojson-literal-empty"⟩, ⟨.geometryExt, "geojson-literal-empty"⟩⟩,
    ⟨31, ⟨.geometryExt, "geometry-as-geojson-literal"⟩, ⟨.geometryExt, "geometry-as-geojson-literal"⟩⟩,
    ⟨32, ⟨.geometryExt, "asGeoJSON-function"⟩, ⟨.geometryExt, "asGeoJSON-function"⟩⟩,
    ⟨33, ⟨.geometryExt, "kml-literal"⟩, ⟨.geometryExt, "kml-literal"⟩⟩,
    ⟨34, ⟨.geometryExt, "kml-literal-srs"⟩, ⟨.geometryExt, "kml-literal-srs"⟩⟩,
    ⟨35, ⟨.geometryExt, "kml-literal-empty"⟩, ⟨.geometryExt, "kml-literal-empty"⟩⟩,
    ⟨36, ⟨.geometryExt, "geometry-as-kml-literal"⟩, ⟨.geometryExt, "geometry-as-kml-literal"⟩⟩,
    ⟨37, ⟨.geometryExt, "asKML-function"⟩, ⟨.geometryExt, "asKML-function"⟩⟩,
    ⟨38, ⟨.geometryExtDggs, "query-functions"⟩, ⟨.geometryExtDggs, "query-functions"⟩⟩,
    ⟨39, ⟨.geometryExtDggs, "query-functions-non-sf"⟩, ⟨.geometryExtDggs, "query-functions-non-sf"⟩⟩,
    ⟨40, ⟨.geometryExtDggs, "srid-function"⟩, ⟨.geometryExtDggs, "srid-function"⟩⟩,
    ⟨41, ⟨.geometryExtDggs, "sa-functions"⟩, ⟨.geometryExtDggs, "sa-functions"⟩⟩,
    ⟨42, ⟨.geometryExtDggs, "dggs-literal"⟩, ⟨.geometryExtDggs, "dggs-literal"⟩⟩,
    ⟨43, ⟨.geometryExtDggs, "dggs-literal-empty"⟩, ⟨.geometryExtDggs, "dggs-literal-empty"⟩⟩,
    ⟨44, ⟨.geometryExtDggs, "geometry-as-dggs-literal"⟩, ⟨.geometryExtDggs, "geometry-as-dggs-literal"⟩⟩,
    ⟨45, ⟨.geometryExtDggs, "asDGGS-function"⟩, ⟨.geometryExtDggs, "asDGGS-function"⟩⟩,
    ⟨46, ⟨.geometryTopology, "relate-query-function"⟩, ⟨.geometryTopology, "relate-query-function"⟩⟩,
    ⟨47, ⟨.geometryTopology, "sf-query-functions"⟩, ⟨.geometryTopology, "sf-query-functions"⟩⟩,
    ⟨48, ⟨.geometryTopology, "eh-query-functions"⟩, ⟨.geometryTopology, "eh-query-functions"⟩⟩,
    ⟨49, ⟨.geometryTopology, "rcc8-query-functions"⟩, ⟨.geometryTopology, "rcc8-query-functions"⟩⟩,
    ⟨50, ⟨.rdfsEntailment, "bgp-rdfs-ent"⟩, ⟨.rdfsEntailment, "bgp-rdfs-ent"⟩⟩,
    ⟨51, ⟨.rdfsEntailment, "wkt-geometry-types"⟩, ⟨.rdfsEntailment, "wkt-geometry-types"⟩⟩,
    ⟨52, ⟨.rdfsEntailment, "gml-geometry-types"⟩, ⟨.rdfsEntailment, "gml-geometry-types"⟩⟩,
    ⟨53, ⟨.queryRewrite, "sf-query-rewrite"⟩, ⟨.queryRewrite, "sf-query-rewrite"⟩⟩,
    ⟨54, ⟨.queryRewrite, "eh-query-rewrite"⟩, ⟨.queryRewrite, "eh-query-rewrite"⟩⟩,
    ⟨55, ⟨.queryRewrite, "rcc8-query-rewrite"⟩, ⟨.queryRewrite, "rcc8-query-rewrite"⟩⟩

  ]

theorem abstractTests_count : abstractTests.length = 55 ∧
    abstractTests.map (·.num) = List.range' 1 55 := by decide

/-- The tests of the conformance classes partition A.1-A.55. -/
theorem conf_tests_partition :
    (confClasses.flatMap (·.tests)) = List.range' 1 55 := by decide

/-- Tests whose named requirement is not a requirement of the document (Observation 24): A.12 and
the four DGGS function tests. -/
theorem dangling_test_requirements :
    (abstractTests.filter fun t => !isReq t.requirement).map (·.num) = [12, 38, 39, 40, 41] := by
  decide

/-- Requirements without an abstract test: Requirement 7 (Core feature properties; the Core class
has tests A.1-A.6 only) and Requirement 40. -/
theorem untested_requirements :
    (requirements.filter fun r => !(abstractTests.any (·.requirement == r.id))).map (·.num) = [7, 40] := by
  decide

/-- Every test identifier mirrors its requirement identifier (`/conf/c/x` for `/req/c/x`). -/
theorem test_ids_mirror_requirements : abstractTests.all fun t => t.id == t.requirement := by decide

/-- Each test belongs to the conformance class of its identifier. -/
theorem tests_in_their_class :
    confClasses.all fun c => c.tests.all fun n =>
      match abstractTests.find? (·.num == n) with
      | some t => t.id.cls == c.cls
      | none => false := by decide

/-- A conformance claim (Clause 2: "GeoSPARQL implementations ... must state which individual ones
they do conform to"): a class with values for its parameters. -/
structure Claim where
  cls : ReqCls
  relationFamily : Option Family := none
  serialization : Option GeomDT := none
  version : Option String := none

/-- A claim gives exactly the parameters its class has (Table 1). -/
def Claim.wellParameterised (c : Claim) : Bool :=
  match confClasses.find? (·.cls == c.cls) with
  | none => false
  | some k =>
    (k.params.contains .relationFamily == c.relationFamily.isSome) &&
    (k.params.contains .serialization == c.serialization.isSome) &&
    (k.params.contains .version == c.version.isSome)

/-- Clause 2: "To support a Conformance Class for a given set of parameter values, an implementation
must support each dependent Conformance Class with the same set of parameter values."  The
dependency graph is Figure 1, an image in the HTML edition; it is a parameter `deps`.  A dependent
class without a parameter is matched by a claim without it. -/
def ClaimsClosed (deps : ReqCls → List ReqCls) (claims : List Claim) : Prop :=
  ∀ c ∈ claims, ∀ d ∈ deps c.cls, ∃ c' ∈ claims, c'.cls = d ∧
    (c'.relationFamily = c.relationFamily ∨ c'.relationFamily = none) ∧
    (c'.serialization = c.serialization ∨ c'.serialization = none) ∧
    (c'.version = c.version ∨ c'.version = none)

theorem example_claim :
    (Claim.mk .geometryTopology (some .rcc8) (some .wkt) (some "1.2.1")).wellParameterised ∧
    !(Claim.mk .core (some .rcc8) none none).wellParameterised := by decide

/-! ## Where the formal content of each requirement is -/

/-- The declaration(s) carrying the formal content of each requirement. -/
def reqFormalContent : List (Nat × String) :=
  [ (1, "SparqlSupport.Req1 (the four SPARQL documents are propositions)"),
    (2, "docClasses"), (3, "docClasses"), (4, "docClasses"), (5, "docClasses"),
    (6, "docSizeProps"), (7, "docFeatureProps"),
    (8, "table2"), (9, "table3"), (10, "table4"),
    (11, "docClasses"), (12, "docClasses"), (13, "docGeometryProps"),
    (14, "parseWkt, wktValid"), (15, "wktSrs"), (16, "interpretPair"), (17, "GeomLit.denotesEmpty"),
    (18, "docSerializationTerms"), (19, "conversionSigs, ConversionLaws"),
    (20, "gmlValid"), (21, "GeomLit.denotesEmpty"), (22, "GmlImpl.Req22"),
    (23, "docSerializationTerms"), (24, "conversionSigs, ConversionLaws"),
    (25, "geoJsonValid"), (26, "GeomLit.srs"), (27, "GeomLit.denotesEmpty"),
    (28, "docSerializationTerms"), (29, "conversionSigs, ConversionLaws"),
    (30, "kmlValid"), (31, "GeomLit.srs"), (32, "GeomLit.denotesEmpty"),
    (33, "docSerializationTerms"), (34, "conversionSigs, ConversionLaws"),
    (35, "parseDggs, dggsValid"), (36, "GeomLit.denotesEmpty"), (37, "docSerializationTerms"),
    (38, "conversionSigs"), (39, "nonTopoSigs, req39Functions, evalCall"),
    (40, "nonTopoSigs, req40Functions, evalCall"), (41, "nonTopoSigs, ConversionLaws.getSRID"),
    (42, "aggregateSigs, GeometryOracle.agg"), (43, "relateWith, evalCall"),
    (44, "table6, evalTopo"), (45, "table7, evalTopo"), (46, "table8, evalTopo"),
    (47, "EntailmentRegime.bgpSolution (Rewrite)"), (48, "sfHierarchy"), (49, "GmlHierarchyConsistent (Rewrite)"),
    (50, "ruleTable sf, ruleHolds (Rewrite)"), (51, "ruleTable eh, ruleHolds (Rewrite)"),
    (52, "ruleTable rcc8, ruleHolds (Rewrite)") ]

theorem every_requirement_mapped : reqFormalContent.map (·.1) = List.range' 1 52 := by decide +kernel

/-! ## Requirement 1 (SPARQL protocol) and Requirement 22 (documented GML profiles) -/

/-- Requirement 1: "Implementations shall support the SPARQL Query Language for RDF SPARQL, the
SPARQL Protocol SPARQLPROT and the SPARQL Query Results XML SPARQLRESX and JSON SPARQLRESJ
Formats."  What each of the four supports means is defined by the four SPARQL documents, so each
is an explicit proposition. -/
structure SparqlSupport where
  query : Prop
  protocol : Prop
  resultsXml : Prop
  resultsJson : Prop

/-- Requirement 1 holds of an implementation iff it supports all four. -/
def SparqlSupport.Req1 (i : SparqlSupport) : Prop :=
  i.query ∧ i.protocol ∧ i.resultsXml ∧ i.resultsJson

/-- Requirement 22: "Implementations shall document supported GML profiles."  An implementation
has a set of supported GML profiles and a set of documented ones (Abstract test A.25: "Examine the
implementation's documentation to verify that the supported GML profiles are documented"). -/
structure GmlImpl where
  supportedProfiles : List String
  documentedProfiles : List String

def GmlImpl.Req22 (i : GmlImpl) : Prop := ∀ p ∈ i.supportedProfiles, p ∈ i.documentedProfiles

theorem req22_no_gml : ({ supportedProfiles := [], documentedProfiles := [] } : GmlImpl).Req22 := by
  intro p hp; cases hp

theorem req22_undocumented :
    ¬ ({ supportedProfiles := ["3.2.1"], documentedProfiles := [] } : GmlImpl).Req22 := by
  intro h; exact absurd (h "3.2.1" (by simp)) (by simp)

/-! ## 10.9.1 Function notes: errors and the output SRS -/

/-- What makes an argument invalid, by 10.9.1: an invalid geometry literal value, a non-fitting
geometry type for the function, an SRS incompatible with the one used for calculations, an invalid
unit IRI.  All four notions are delegated (Simple Features, the SRS registry, unit vocabularies).
"An argument of an unexpected type" is `argsTypeCheck`. -/
structure Validity where
  validLiteral : GeomLit → Bool
  fitsFunction : String → GeomLit → Bool
  srsCompatible : List GeomLit → Bool
  validUnit : String → Bool

/-- An argument list is invalid (10.9.1). -/
def Validity.invalid {Dbl : Type} (V : Validity) (s : Sig) (args : List (Val Dbl)) : Bool :=
  !argsTypeCheck s args ||
  args.any (fun | .geom l => !V.validLiteral l || !V.fitsFunction s.name l | _ => false) ||
  !V.srsCompatible (args.filterMap fun | .geom l => some l | _ => none) ||
  (args.zip s.params).any fun (v, (n, _)) =>
    match v with | .uri u => n == "units" && !V.validUnit u | _ => false

/-- "An invocation of any of the following functions with invalid arguments produces an error":
`evalCall` returns `none` for invalid arguments of every non-topological function of the clause
(the oracle's answers, for the property that its computations err on them). -/
def ErrorsOnInvalid {Dbl : Type} (O : GeometryOracle Dbl) (V : Validity) : Prop :=
  ∀ s ∈ nonTopoSigs, ∀ args : List (Val Dbl), V.invalid s args = true → O.call s.name args = none

/-- The SRS of the first geometry literal argument. -/
def firstGeomSrs {Dbl : Type} (gmlSrs : String → Option String) (args : List (Val Dbl)) :
    Option String :=
  (args.findSome? fun | .geom l => some l | _ => none).bind (·.srs gmlSrs)

/-- 10.9.1: "Functions returning a new geometry literal should follow the SRS defined in the
literal format of the first geometry literal input parameter. If no geometry literal input
parameter is present, a geometry result should be returned in the CRS84 SRS." (Same exceptions as
for the format: `transform` converts.) -/
def FollowsOutputSrs {Dbl : Type} (O : GeometryOracle Dbl) (gmlSrs : String → Option String) : Prop :=
  ∀ s ∈ nonTopoSigs, s.ret = .geomLiteral → s.name ≠ "transform" →
    ∀ args l, O.call s.name args = some (.geom l) →
      l.srs gmlSrs = (if args.any (fun | .geom _ => true | _ => false) then firstGeomSrs gmlSrs args
                      else some crs84)

end Owl2Verify.SemWeb.Full.GeoSparql
