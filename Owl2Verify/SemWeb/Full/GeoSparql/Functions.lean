import Owl2Verify.SemWeb.Full.GeoSparql.Relations
import Owl2Verify.SemWeb.Full.GeoSparql.Literals
/-!
# OGC GeoSPARQL 1.1: SPARQL extension functions

Sections 10.8.x.3 (conversion functions), 10.9 (non-topological query functions, with the function
notes of 10.9.1), 10.10 (spatial aggregate functions), 11.2-11.5 (topological query functions),
Annex B.1 (normative summary table) and B.2 (mapping to Simple Features Access).

Geometry is a parameter.  A `GeometryOracle` supplies, for geometry literals, the DE-9IM matrix of
two geometries, the dimension class (P/L/A) used by the "Applies To" columns, and the results of all
non-topological and aggregate functions.  The topological functions are then *defined* from the
matrix and the DE-9IM tables (Section 11 "Each query function is associated with a defining DE-9IM
intersection pattern").  The properties the document states of the other functions (SRS
preservation, CRS84 conversion, empty literals, output format) are stated as laws an oracle may be
assumed to satisfy.
-/
namespace Owl2Verify.SemWeb.Full.GeoSparql

/-! ## Signatures -/

/-- Argument and result types as written in the signatures. -/
inductive ArgType where
  | geomLiteral        -- ogc:geomLiteral
  | wktLiteral | gmlLiteral | geoJSONLiteral | kmlLiteral | dggsLiteral
  | dggsLiteralCap     -- "geo:DggsLiteral" (10.8.5.3, as printed)
  | double | integer | boolean | anyURI | string
  | rdfResource        -- "rdf:Resource" (10.9.3)
  | rdfsResource       -- "rdfs:Resource" (B.1)
  deriving DecidableEq, Repr

/-- A function signature: name (local name in `geof:`), parameters, result, clause. -/
structure Sig where
  name : String
  params : List (String × ArgType)
  ret : ArgType
  clause : String
  deriving DecidableEq, Repr

def g1 : String × ArgType := ("geom", .geomLiteral)
def gg : List (String × ArgType) := [("geom1", .geomLiteral), ("geom2", .geomLiteral)]

/-- 10.8.x.3 conversion functions, verbatim signatures. -/
def conversionSigs : List Sig :=
  [ ⟨"asWKT", [g1], .wktLiteral, "10.8.1.3"⟩,
    ⟨"asGML", [g1, ("gmlProfile", .string)], .gmlLiteral, "10.8.2.3"⟩,
    ⟨"asGeoJSON", [g1], .geoJSONLiteral, "10.8.3.3"⟩,
    ⟨"asKML", [g1], .kmlLiteral, "10.8.4.3"⟩,
    ⟨"asDGGS", [g1, ("specificDggsDatatype", .anyURI)], .dggsLiteralCap, "10.8.5.3"⟩ ]

/-- 10.9.2-10.9.39 non-topological query functions, verbatim signatures, in document order. -/
def nonTopoSigs : List Sig :=
  [ ⟨"metricArea", [g1], .double, "10.9.2"⟩,
    ⟨"area", [g1, ("units", .anyURI)], .rdfResource, "10.9.3"⟩,
    ⟨"boundary", [g1], .geomLiteral, "10.9.4"⟩,
    ⟨"boundingCircle", [g1], .geomLiteral, "10.9.5"⟩,
    ⟨"metricBuffer", [g1, ("radius", .double)], .geomLiteral, "10.9.6"⟩,
    ⟨"buffer", [g1, ("radius", .double), ("units", .anyURI)], .geomLiteral, "10.9.7"⟩,
    ⟨"centroid", [g1], .geomLiteral, "10.9.8"⟩,
    ⟨"convexHull", [g1], .geomLiteral, "10.9.9"⟩,
    ⟨"concaveHull", [g1], .geomLiteral, "10.9.10"⟩,
    ⟨"coordinateDimension", [g1], .integer, "10.9.11"⟩,
    ⟨"difference", gg, .geomLiteral, "10.9.12"⟩,
    ⟨"dimension", [g1], .integer, "10.9.13"⟩,
    ⟨"metricDistance", gg, .double, "10.9.14"⟩,
    ⟨"distance", gg ++ [("units", .anyURI)], .double, "10.9.15"⟩,
    ⟨"envelope", [g1], .geomLiteral, "10.9.16"⟩,
    ⟨"geometryN", [g1, ("geomindex", .integer)], .geomLiteral, "10.9.17"⟩,
    ⟨"geometryType", [g1], .anyURI, "10.9.18"⟩,
    ⟨"intersection", gg, .geomLiteral, "10.9.19"⟩,
    ⟨"is3D", [g1], .boolean, "10.9.20"⟩,
    ⟨"isEmpty", [g1], .boolean, "10.9.21"⟩,
    ⟨"isMeasured", [g1], .boolean, "10.9.22"⟩,
    ⟨"isSimple", [g1], .boolean, "10.9.23"⟩,
    ⟨"metricLength", [g1], .double, "10.9.24"⟩,
    ⟨"length", [g1, ("units", .anyURI)], .double, "10.9.25"⟩,
    ⟨"maxX", [g1], .double, "10.9.26"⟩, ⟨"maxY", [g1], .double, "10.9.27"⟩,
    ⟨"maxZ", [g1], .double, "10.9.28"⟩, ⟨"minX", [g1], .double, "10.9.29"⟩,
    ⟨"minY", [g1], .double, "10.9.30"⟩, ⟨"minZ", [g1], .double, "10.9.31"⟩,
    ⟨"numGeometries", [g1], .integer, "10.9.32"⟩,
    ⟨"perimeter", [g1, ("unit", .anyURI)], .double, "10.9.33"⟩,
    ⟨"metricPerimeter", [g1], .double, "10.9.34"⟩,
    ⟨"spatialDimension", [g1], .integer, "10.9.35"⟩,
    ⟨"symDifference", gg, .geomLiteral, "10.9.36"⟩,
    ⟨"transform", [g1, ("srsIRI", .anyURI)], .geomLiteral, "10.9.37"⟩,
    ⟨"union", gg, .geomLiteral, "10.9.38"⟩,
    ⟨"getSRID", [g1], .anyURI, "10.9.39"⟩ ]

/-- 10.10 spatial aggregate functions (the parameter ranges over the group, SPARQL aggregate). -/
def aggregateSigs : List Sig :=
  [ ⟨"aggBoundingBox", [g1], .geomLiteral, "10.10.1"⟩,
    ⟨"aggBoundingCircle", [g1], .geomLiteral, "10.10.2"⟩,
    ⟨"aggCentroid", [g1], .geomLiteral, "10.10.3"⟩,
    ⟨"aggConcaveHull", [g1, ("targetPercent", .double)], .geomLiteral, "10.10.4"⟩,
    ⟨"aggConvexHull", [g1], .geomLiteral, "10.10.5"⟩,
    ⟨"aggUnion", [g1], .geomLiteral, "10.10.6"⟩ ]

/-- 11.2 `geof:relate` and the 24 functions of Tables 6-8. -/
def topologySigs : List Sig :=
  ⟨"relate", gg ++ [("pattern-matrix", .string)], .boolean, "11.2"⟩ ::
  ((table6 ++ table7 ++ table8).map fun r =>
    ⟨r.iri, gg, .boolean,
     if hasPrefixS r.iri "sf" then "11.3" else if hasPrefixS r.iri "eh" then "11.4" else "11.5"⟩)
where hasPrefixS (s p : String) : Bool := p.toList.isPrefixOf s.toList

def allSigs : List Sig := conversionSigs ++ nonTopoSigs ++ aggregateSigs ++ topologySigs

theorem allSigs_count : allSigs.length = 5 + 38 + 6 + 25 := by decide
theorem allSigs_names_nodup : (allSigs.map (·.name)).Nodup := by decide

def findSig (n : String) : Option Sig := allSigs.find? (·.name == n)

/-! ## Req 39, 40, 41, 42 function lists against the clauses -/

def req39Functions : List String :=
  ["boundary", "boundingCircle", "metricBuffer", "buffer", "centroid", "convexHull", "concaveHull",
   "coordinateDimension", "difference", "dimension", "metricDistance", "distance", "envelope",
   "geometryType", "intersection", "is3D", "isEmpty", "isMeasured", "isSimple", "spatialDimension",
   "symDifference", "transform", "union"]

def req40Functions : List String :=
  ["metricLength", "length", "metricPerimeter", "perimeter", "metricArea", "area", "geometryN",
   "maxX", "maxY", "maxZ", "minX", "minY", "minZ", "numGeometries"]

def req41Functions : List String := ["getSRID"]

def req42Functions : List String :=
  ["aggBoundingBox", "aggBoundingCircle", "aggCentroid", "aggConcaveHull", "aggConvexHull",
   "aggUnion"]

/-- Req 39 and Req 40 partition the functions of 10.9.2-10.9.38, Req 41 names 10.9.39 and Req 42 names
exactly the functions of 10.10. -/
theorem requirement_function_lists :
    (req39Functions ++ req40Functions ++ req41Functions).length = nonTopoSigs.length ∧
    (req39Functions ++ req40Functions ++ req41Functions).all
      (fun n => nonTopoSigs.any (·.name == n)) ∧
    (req39Functions ++ req40Functions ++ req41Functions).Nodup ∧
    req42Functions = aggregateSigs.map (·.name) := by decide

/-! ## Annex B.1 Functions Summary Table (normative) -/

/-- One row of Table B.1: name as printed, input datatypes, input subtypes (text), output datatype,
output subtype (text).  "1 or more ogc:geomLiteral" is written as one geometry literal with
`aggregate := true`. -/
structure B1Row where
  name : String
  inputs : List ArgType
  inputSubtypes : String
  output : ArgType
  outputSubtype : String
  aggregate : Bool := false
  deriving Repr

def G : ArgType := .geomLiteral

def tableB1 : List B1Row :=
  [ -- Simple Features Functions
    ⟨"sfContains", [G, G], "1x Polygon, 1x Geometry", .boolean, "", false⟩,
    ⟨"sfCrosses", [G, G], "1x Point or LineString, 1 x LineString or Polygon", .boolean, "", false⟩,
    ⟨"sfDisjoint", [G, G], "2x Geometry", .boolean, "", false⟩,
    ⟨"sfEquals", [G, G], "2x Geometry", .boolean, "", false⟩,
    ⟨"sfIntersects", [G, G], "2x Polygon", .boolean, "", false⟩,
    ⟨"sfOverlaps", [G, G], "2x Point or 2x LineString or 2x Polygon", .boolean, "", false⟩,
    ⟨"sfTouches", [G, G], "2x Geometry but not Point", .boolean, "", false⟩,
    ⟨"sfWithin", [G, G], "1x Geometry, 1x Polygon", .boolean, "", false⟩,
    -- Egenhofer Functions
    ⟨"ehContains", [G, G], "1x Polygon, 1x Geometry", .boolean, "", false⟩,
    ⟨"ehCoveredBy", [G, G], "1x Polygon, 1x Geometry", .boolean, "", false⟩,
    ⟨"ehCovers", [G, G], "1x Polygon, 1x Geometry", .boolean, "", false⟩,
    ⟨"ehDisjoint", [G, G], "2x Geometry", .boolean, "", false⟩,
    ⟨"ehEquals", [G, G], "2x Geometry", .boolean, "", false⟩,
    ⟨"ehMeet", [G, G], "2x Geometry but not Point", .boolean, "", false⟩,
    ⟨"ehOverlap", [G, G], "2x Geometry", .boolean, "", false⟩,
    ⟨"ehInside", [G, G], "2x Geometry", .boolean, "", false⟩,
    -- Region Connection Calculus Functions
    ⟨"rcc8dcc", [G, G], "2x Polygon", .boolean, "", false⟩,
    ⟨"rcc8ecc", [G, G], "2x Polygon", .boolean, "", false⟩,
    ⟨"rcc8eq", [G, G], "2x Polygon", .boolean, "", false⟩,
    ⟨"rcc8ntpp", [G, G], "2x Polygon", .boolean, "", false⟩,
    ⟨"rcc8ntppi", [G, G], "2x Polygon", .boolean, "", false⟩,
    ⟨"rcc8po", [G, G], "2x Polygon", .boolean, "", false⟩,
    ⟨"rcc8tpp", [G, G], "2x Polygon", .boolean, "", false⟩,
    ⟨"rcc8tppi", [G, G], "2x Polygon", .boolean, "", false⟩,
    -- Spatial Aggregate Functions
    ⟨"aggBoundingBox", [G], "", G, "square Polygon (not DGGS), CellList (DGGS)", true⟩,
    ⟨"aggBoundingCircle", [G], "", G, "Polygon (not DGGS) CellList (DGGS)", true⟩,
    ⟨"aggCentroid", [G], "", G, "Point (not DGGS), Cell (DGGS)", true⟩,
    ⟨"aggConcaveHull", [G], "", G, "Polygon (not DGGS), CellList (DGGS)", true⟩,
    ⟨"aggConvexHull", [G], "", G, "Polygon (not DGGS), CellList (DGGS)", true⟩,
    ⟨"aggUnion", [G], "", G, "Polygon (not DGGS), CellList (DGGS)", true⟩,
    -- Non-topological Query Functions
    ⟨"metricArea", [G], "Polygon", .double, "", false⟩,
    ⟨"area", [G], "Polygon", .double, "", false⟩,
    ⟨"boundary", [G], "Geometry", G, "LineString (not DGGS), OrderedCellList (DGGS)", false⟩,
    ⟨"buffer", [G, .double, .anyURI], "any", G, "(Multi)Polygon (not DGGS), CellList (DGGS)", false⟩,
    ⟨"convexHull", [G], "Geometry", G, "LineString (not DGGS)", false⟩,
    ⟨"coordinateDimension", [G], "Geometry", .integer, "", false⟩,
    ⟨"difference", [G, G], "2x Geometry", G, "(Multi)Polygon (not DGGS), CellList (DGGS)", false⟩,
    ⟨"dimension", [G], "Geometry", .double, "", false⟩,
    ⟨"metricDistance", [G, G, .anyURI], "2x Geometry", .double, "", false⟩,
    ⟨"distance", [G, G, .anyURI], "2x Geometry", .rdfsResource, "", false⟩,
    ⟨"envelope", [G, .anyURI], "Geometry", G, "(Multi)Polygon (not DGGS), CellList (DGGS)", false⟩,
    ⟨"geometryN", [G], "GeometryCollection (not DGGS)", .double, "", false⟩,
    ⟨"geometryType", [G], "Geometry", .anyURI, "", false⟩,
    ⟨"getSRID", [G], "Geometry", .anyURI, "", false⟩,
    ⟨"intersection", [G, G], "2x Geometry", G, "Polygon (not DGGS), CellList (DGGS)", false⟩,
    ⟨"is3D", [G], "Geometry", .boolean, "", false⟩,
    ⟨"isEmpty", [G], "Geometry", .boolean, "", false⟩,
    ⟨"isMeasured", [G], "Geometry", .boolean, "", false⟩,
    ⟨"isSimple", [G], "Geometry", .boolean, "", false⟩,
    ⟨"metricLength", [G], "Geometry", .double, "", false⟩,
    ⟨"length", [G], "Geometry", .rdfsResource, "", false⟩,
    ⟨"numGeometries", [G], "Geometry (not DGGS)", .double, "", false⟩,
    ⟨"metricPerimeter", [G], "Geometry", .double, "", false⟩,
    ⟨"perimeter", [G], "Geometry", .rdfsResource, "", false⟩,
    ⟨"spatialDimension", [G], "Geometry", .integer, "", false⟩,
    ⟨"symDifference", [G, G], "2x Geometry", G, "(Multi)Polygon (not DGGS), CellList DGGS)", false⟩,
    ⟨"transform", [G, .anyURI], "Geometry", G, "Geometry", false⟩,
    ⟨"union", [G, G], "2x Geometry", G, "Polygon (not DGGS), CellList (DGGS)", false⟩,
    -- Serialization Functions
    ⟨"asDGGS", [G], "Geometry", .dggsLiteral, "", false⟩,
    ⟨"asGeoJSON", [G], "Geometry", .geoJSONLiteral, "", false⟩,
    ⟨"asGML", [G, .string], "Geometry", .gmlLiteral, "", false⟩,
    ⟨"asKML", [G], "Geometry", .kmlLiteral, "", false⟩,
    ⟨"asWKT", [G], "Geometry", .wktLiteral, "", false⟩,
    -- Extent Functions
    ⟨"getSRID", [G], "Geometry", .anyURI, "", false⟩,
    ⟨"maxX", [G], "Geometry", .double, "", false⟩, ⟨"maxY", [G], "Geometry", .double, "", false⟩,
    ⟨"maxZ", [G], "Geometry", .double, "", false⟩, ⟨"minX", [G], "Geometry", .double, "", false⟩,
    ⟨"minY", [G], "Geometry", .double, "", false⟩, ⟨"minZ", [G], "Geometry", .double, "", false⟩,
    -- Other Functions
    ⟨"relate", [G, G], "", .string, "", false⟩ ]

/-- Kinds of disagreement between a clause signature and Table B.1. -/
inductive SigDiff where
  | missingInB1 | inputsDiffer | outputDiffers
  deriving DecidableEq, Repr

def sigVsB1 (s : Sig) : List SigDiff :=
  match tableB1.find? (·.name == s.name) with
  | none => [.missingInB1]
  | some b =>
    (if s.params.map (·.2) == b.inputs then [] else [.inputsDiffer]) ++
    (if s.ret == b.output then [] else [.outputDiffers])

/-- Clause signatures that Table B.1 contradicts or omits (Observation 20).  Expected values from a
row-by-row reading of the two places in the document. -/
theorem clauses_vs_B1 :
    (allSigs.filterMap fun s => let d := sigVsB1 s; if d.isEmpty then none else some (s.name, d)) =
      [ ("asDGGS", [.inputsDiffer, .outputDiffers]),
        ("area", [.inputsDiffer, .outputDiffers]),
        ("boundingCircle", [.missingInB1]), ("metricBuffer", [.missingInB1]),
        ("centroid", [.missingInB1]), ("concaveHull", [.missingInB1]),
        ("dimension", [.outputDiffers]),
        ("metricDistance", [.inputsDiffer]),
        ("distance", [.outputDiffers]),
        ("envelope", [.inputsDiffer]),
        ("geometryN", [.inputsDiffer, .outputDiffers]),
        ("length", [.inputsDiffer, .outputDiffers]),
        ("numGeometries", [.outputDiffers]),
        ("perimeter", [.inputsDiffer, .outputDiffers]),
        ("aggConcaveHull", [.inputsDiffer]),
        ("relate", [.inputsDiffer, .outputDiffers]),
        ("rcc8dc", [.missingInB1]), ("rcc8ec", [.missingInB1]) ] := by decide

/-- B.1 rows naming no function of the clauses, and the duplicated row. -/
theorem B1_unknown_and_duplicate :
    (tableB1.filter fun b => !(allSigs.any (·.name == b.name))).map (·.name) = ["rcc8dcc", "rcc8ecc"] ∧
    (tableB1.filter (·.name == "getSRID")).length = 2 := by decide

/-! ## Annex B.2 GeoSPARQL to SFA mapping -/

/-- Table B.2: (GeoSPARQL function, in 1.0, in 1.1, SFA function); empty first column = SFA
function with no GeoSPARQL counterpart. -/
def tableB2 : List (String × Bool × Bool × String) :=
  [ ("metricArea", false, true, "Area"), ("area", false, true, "Area"), ("", false, false, "AsBinary"),
    ("asWKT", true, true, "AsText"), ("boundary", true, true, "Boundary"),
    ("buffer", true, true, "Buffer"), ("", false, false, "Centroid"),
    ("convexHull", true, true, "ConvexHull"), ("coordinateDimension", false, true, ""),
    ("difference", true, true, "Difference"), ("dimension", false, true, "Dimension"),
    ("metricDistance", false, true, "Distance"), ("distance", true, true, "Distance"),
    ("", false, false, "EndPoint"), ("envelope", true, true, "Envelope"),
    ("geometryN", false, true, "GeometryN"), ("geometryType", false, true, "GeometryType"),
    ("getSRID", true, true, "SRID"), ("", false, false, "InteriorRingN"),
    ("intersection", true, true, "Intersection"), ("is3D", false, true, ""),
    ("", false, false, "IsClosed"), ("isEmpty", false, true, "IsEmpty"), ("isMeasured", false, true, ""),
    ("", false, false, "IsRing"), ("isSimple", false, true, "IsSimple"),
    ("metricLength", false, true, "Length"), ("length", false, true, "Length"),
    ("maxX", false, true, ""), ("maxY", false, true, ""), ("maxZ", false, true, ""),
    ("minX", false, true, ""), ("minY", false, true, ""), ("minZ", false, true, ""),
    ("numGeometries", false, true, "NumGeometries"), ("", false, false, "NumInteriorRing"),
    ("", false, false, "NumPoints"), ("perimeterLength", false, true, ""),
    ("perimeter", false, true, ""), ("", false, false, "PointN"), ("", false, false, "PointOnSurface"),
    ("spatialDimension", false, true, ""), ("", false, false, "StartPoint"),
    ("symDifference", true, true, "SymDifference"), ("transform", false, true, ""),
    ("union", true, true, "Union"), ("", false, false, "X"), ("", false, false, "Y") ]

/-- The non-topological functions of GeoSPARQL 1.0 (OGC 11-052r4, Clause 8.7). -/
def v10NonTopoFunctions : List String :=
  ["distance", "buffer", "convexHull", "intersection", "union", "difference", "symDifference",
   "envelope", "boundary", "getSRID"]

/-- B.2 names a function `perimeterLength` that is not defined; it marks `asWKT` as present in 1.0,
which had no such function; and it has no row for the 1.1 functions `boundingCircle`,
`metricBuffer`, `centroid` (only the SFA side "Centroid" with an empty GeoSPARQL column),
`concaveHull`, `metricPerimeter`. -/
theorem B2_checks :
    (tableB2.filter fun r => r.1 != "" && !(allSigs.any (·.name == r.1))).map (·.1) =
      ["perimeterLength"] ∧
    (tableB2.filter fun r => r.2.1 && !v10NonTopoFunctions.contains r.1).map (·.1) = ["asWKT"] ∧
    ((nonTopoSigs.map (·.name)).filter fun n => !(tableB2.any (·.1 == n))) =
      ["boundingCircle", "metricBuffer", "centroid", "concaveHull", "metricPerimeter"] := by decide

/-! ## Values, the geometry oracle and evaluation -/

/-- Values passed to and returned by the functions.  `Dbl` is the type used for `xsd:double`
(floating point is not modelled). -/
inductive Val (Dbl : Type) where
  | geom (l : GeomLit)
  | dbl (d : Dbl)
  | int (i : Int)
  | bool (b : Bool)
  | uri (s : String)
  | str (s : String)
  deriving Repr

/-- Whether a value has a declared type. -/
def Val.hasType {Dbl : Type} : Val Dbl → ArgType → Bool
  | .geom _, .geomLiteral => true
  | .geom l, .wktLiteral => l.dt == .wkt
  | .geom l, .gmlLiteral => l.dt == .gml
  | .geom l, .geoJSONLiteral => l.dt == .geoJSON
  | .geom l, .kmlLiteral => l.dt == .kml
  | .geom l, .dggsLiteral => l.dt == .dggs
  | .geom l, .dggsLiteralCap => l.dt == .dggs
  | .dbl _, .double => true
  | .int _, .integer => true
  | .bool _, .boolean => true
  | .uri _, .anyURI => true
  | .str _, .string => true
  | _, .rdfResource => true
  | _, .rdfsResource => true
  | _, _ => false

/-- The geometry computations, all delegated (Simple Features, the SRS registry, unit
vocabularies).  `none` is an evaluation error (10.9.1: invalid literal, non-fitting geometry
type, incompatible spatial reference system, invalid unit IRI). -/
structure GeometryOracle (Dbl : Type) where
  /-- DE-9IM matrix of two geometries, computed in the SRS of the first (11.3 "the spatial
  reference system of geom1 is used for spatial calculations"). -/
  relate : GeomLit → GeomLit → Option Mat
  /-- Topological dimension class of a geometry (for the "Applies To" columns). -/
  gtype : GeomLit → Option GType
  /-- Non-topological and conversion functions, by local name. -/
  call : String → List (Val Dbl) → Option (Val Dbl)
  /-- Aggregate functions over a group of geometry literals (plus extra arguments). -/
  agg : String → List GeomLit → List (Val Dbl) → Option (Val Dbl)

/-- 10.9.1: "An invocation of any of the following functions with invalid arguments produces an
error. An invalid argument includes ... An argument of an unexpected type". -/
def argsTypeCheck {Dbl : Type} (s : Sig) (args : List (Val Dbl)) : Bool :=
  args.length == s.params.length && (args.zip s.params).all fun (v, (_, t)) => v.hasType t

/-- Reading of the "Applies To" column (see `Relations.lean`). -/
inductive Reading where
  | allRows | typed
  deriving DecidableEq, Repr

/-- Applies-To of a topology function, from the property tables (Tables 6-8 have none). -/
def appliesOf (iri : String) : Applies :=
  match (findRel table2 iri).orElse fun _ => (findRel table3 iri).orElse fun _ => findRel table4 iri with
  | some r => r.applies
  | none => .all

/-- A topological query function of Tables 6-8, evaluated from the matrix. -/
def evalTopo {Dbl : Type} (O : GeometryOracle Dbl) (rd : Reading) (iri : String)
    (a b : GeomLit) : Option Bool := do
  let r ← (findFun table6 iri).orElse fun _ => (findFun table7 iri).orElse fun _ => findFun table8 iri
  let m ← O.relate a b
  match rd with
  | .allRows => r.holdsAll m
  | .typed => do
    let ta ← O.gtype a
    let tb ← O.gtype b
    r.holdsTypedWith (appliesOf iri) (ta, tb) m

/-- A call of any GeoSPARQL function (non-aggregate): type check against the clause signature,
then the defining DE-9IM pattern for topological functions, `relateWith` for `geof:relate`, and the
oracle for the rest. -/
def evalCall {Dbl : Type} (O : GeometryOracle Dbl) (rd : Reading) (name : String)
    (args : List (Val Dbl)) : Option (Val Dbl) := do
  let s ← findSig name
  if !argsTypeCheck s args then none else
  if aggregateSigs.any (·.name == name) then none else
  match name, args with
  | "relate", [.geom a, .geom b, .str p] => do
    let m ← O.relate a b
    let r ← relateWith m p
    some (.bool r)
  | _, [.geom a, .geom b] =>
    if topologySigs.any (·.name == name) then (evalTopo O rd name a b).map Val.bool
    else O.call name args
  | _, _ => O.call name args

/-! ## Laws the document states of the functions -/

/-- The matrix of `(b, a)` is the transpose of that of `(a, b)` (a property of DE-9IM, not stated
in the document but relied on by the symmetric relations). -/
def TransposeLaw {Dbl : Type} (O : GeometryOracle Dbl) : Prop :=
  ∀ a b, O.relate b a = (O.relate a b).map Mat.transpose

/-- Results have the declared result type. -/
def RespectsSignatures {Dbl : Type} (O : GeometryOracle Dbl) : Prop :=
  ∀ s ∈ nonTopoSigs ++ conversionSigs, ∀ args v, O.call s.name args = some v → v.hasType s.ret = true

/-- 10.9.1 "Functions returning a new geometry literal should follow the literal format of the first
geometry literal input parameter. If no geometry literal input parameter is present, a WKT literal
shall be returned." -/
def expectedOutputDT {Dbl : Type} (args : List (Val Dbl)) : GeomDT :=
  match args.findSome? (fun | .geom l => some l.dt | _ => none) with
  | some d => d
  | none => .wkt

/-- The recommendation of 10.9.1, for the functions returning `ogc:geomLiteral` other than
`transform` (which converts) and the conversion functions (whose result type is fixed). -/
def FollowsOutputFormat {Dbl : Type} (O : GeometryOracle Dbl) : Prop :=
  ∀ s ∈ nonTopoSigs, s.ret = .geomLiteral → s.name ≠ "transform" →
    ∀ args l, O.call s.name args = some (.geom l) → l.dt = expectedOutputDT args

/-- Every function of the document that returns a geometry literal has a geometry literal
parameter, so the "shall" sentence of 10.9.1 (no geometry input: return WKT) never applies to a
function of this document (Observation 21). -/
theorem wkt_default_vacuous :
    (allSigs.filter fun s => s.ret == .geomLiteral && !(s.params.any (·.2 == .geomLiteral))).isEmpty := by
  decide

/-- Conversion laws: 10.8.1.3 asWKT "preserving the spatial reference system", 10.8.2.3 asGML
"preserving the coordinate reference system", 10.8.3.3 / 10.8.4.3 "Coordinates are converted to the
CRS84 coordinate system"; 10.9.39 getSRID "returns the spatial reference system IRI for geom". -/
structure ConversionLaws {Dbl : Type} (O : GeometryOracle Dbl) (gmlSrs : String → Option String) :
    Prop where
  getSRID : ∀ l, l.srs gmlSrs ≠ none → O.call "getSRID" [.geom l] = (l.srs gmlSrs).map Val.uri
  asWKT_srs : ∀ l r, O.call "asWKT" [.geom l] = some (.geom r) → r.dt = .wkt ∧ r.srs gmlSrs = l.srs gmlSrs
  asGML_srs : ∀ l p r, O.call "asGML" [.geom l, .str p] = some (.geom r) →
    r.dt = .gml ∧ r.srs gmlSrs = l.srs gmlSrs
  asGeoJSON_crs84 : ∀ l r, O.call "asGeoJSON" [.geom l] = some (.geom r) → r.dt = .geoJSON
  asKML_crs84 : ∀ l r, O.call "asKML" [.geom l] = some (.geom r) → r.dt = .kml

/-- The output of `asGeoJSON` is in CRS84 (follows from the datatype, Req 26). -/
theorem asGeoJSON_output_crs84 {Dbl : Type} (O : GeometryOracle Dbl) (g : String → Option String)
    (h : ConversionLaws O g) (l r : GeomLit) (hc : O.call "asGeoJSON" [.geom l] = some (.geom r)) :
    r.srs g = some crs84 := by
  have := h.asGeoJSON_crs84 l r hc
  cases r; simp_all [GeomLit.srs]

/-- Req 17 etc. with 10.9.21: an empty literal is the empty geometry. -/
def EmptyLaw {Dbl : Type} (O : GeometryOracle Dbl) : Prop :=
  ∀ d, O.call "isEmpty" [.geom ⟨d, ""⟩] = some (.bool true)

/-- 10.9.2 / 10.9.3 "Must return zero for all geometry types other than Polygon."  `zero` is the
value 0 of the double type; the geometry type IRI comes from `geof:geometryType`. -/
def AreaZeroLaw {Dbl : Type} (O : GeometryOracle Dbl) (zero : Dbl) : Prop :=
  ∀ l t, O.call "geometryType" [.geom l] = some (.uri t) → t ≠ sfNS ++ "Polygon" →
    O.call "metricArea" [.geom l] = some (.dbl zero)

/-- Read literally, the area law makes the area of every MultiPolygon zero (Observation 22). -/
theorem multipolygon_area_zero {Dbl : Type} (O : GeometryOracle Dbl) (zero : Dbl)
    (h : AreaZeroLaw O zero) (l : GeomLit)
    (ht : O.call "geometryType" [.geom l] = some (.uri (sfNS ++ "MultiPolygon"))) :
    O.call "metricArea" [.geom l] = some (.dbl zero) :=
  h l _ ht (by decide)

/-! ## Consequences for the topological functions -/

theorem samePatternSet_matches (p q : Pattern) (h : samePatternSet p q = true) (m : Mat) :
    p.matches m = q.matches m := by
  simp only [samePatternSet, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Pattern.matches]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hm⟩; exact ⟨r, List.contains_iff_mem.mp (h.1 r hr), hm⟩
  · rintro ⟨r, hr, hm⟩; exact ⟨r, List.contains_iff_mem.mp (h.2 r hr), hm⟩

theorem Row.transpose_transpose (r : Row) : r.transpose.transpose = r := by cases r; rfl

theorem Pattern.transpose_transpose (p : Pattern) : p.transpose.transpose = p := by
  simp [Pattern.transpose, List.map_map, Function.comp_def, Row.transpose_transpose]

/-- A transposition-closed pattern denotes a symmetric relation on matrices. -/
theorem symmetric_of_closed (p : Pattern) (h : samePatternSet p.transpose p = true) (m : Mat) :
    p.matches m.transpose = p.matches m := by
  have h1 := Pattern.matches_transpose p.transpose m
  rw [Pattern.transpose_transpose] at h1
  rw [h1]; exact samePatternSet_matches _ _ h m

/-- Under the transpose law and the all-rows reading, the symmetric relations of the three families
are symmetric functions. -/
theorem symmetric_functions {Dbl : Type} (O : GeometryOracle Dbl) (hT : TransposeLaw O)
    (iri : String) (r : FunRow) (p : Pattern)
    (hr : ((findFun table6 iri).orElse fun _ => (findFun table7 iri).orElse fun _ => findFun table8 iri) = some r)
    (hp : cellsPattern r.cells = some p) (hs : samePatternSet p.transpose p = true) (a b : GeomLit) :
    evalTopo O .allRows iri a b = evalTopo O .allRows iri b a := by
  simp only [evalTopo, hr, hT a b]
  cases O.relate a b with
  | none => rfl
  | some m => simp [FunRow.holdsAll, hp, symmetric_of_closed p hs m]

/-- The hypotheses of `symmetric_functions` hold for the twelve symmetric relations. -/
theorem symmetric_hypotheses :
    symmetricRels.all fun iri =>
      match ((findFun table6 iri).orElse fun _ => (findFun table7 iri).orElse fun _ => findFun table8 iri) with
      | some r => match cellsPattern r.cells with
        | some p => samePatternSet p.transpose p
        | none => false
      | none => false := by decide

/-- 11.2 against 11.3: `geof:sfEquals(a, b)` is `geof:relate(a, b, "TFFFTFFFT")` (all-rows reading). -/
theorem sfEquals_is_relate {Dbl : Type} (O : GeometryOracle Dbl) (a b : GeomLit) :
    evalCall O .allRows "sfEquals" [.geom a, .geom b] =
      evalCall O .allRows "relate" [.geom a, .geom b, .str "TFFFTFFFT"] := by
  have h1 : findSig "sfEquals" = some ⟨"sfEquals", gg, .boolean, "11.3"⟩ := by decide
  have h2 : findSig "relate" = some ⟨"relate", gg ++ [("pattern-matrix", .string)], .boolean, "11.2"⟩ := by
    decide
  have hagg1 : (aggregateSigs.any (·.name == "sfEquals")) = false := by decide
  have hagg2 : (aggregateSigs.any (·.name == "relate")) = false := by decide
  have htopo : (topologySigs.any (·.name == "sfEquals")) = true := by decide
  have hf : ((findFun table6 "sfEquals").or ((findFun table7 "sfEquals").or (findFun table8 "sfEquals"))) =
      some ⟨"sfEquals", [([], "(TFFFTFFFT)")]⟩ := by decide
  have hp : cellsPattern [([], "(TFFFTFFFT)")] = some [rowEquals] := by decide
  have h3 : parseRow "TFFFTFFFT" = some rowEquals := by decide
  cases hm : O.relate a b with
  | none =>
    simp [evalCall, evalTopo, h1, h2, hagg1, hagg2, htopo, hf, hm, argsTypeCheck, gg, Val.hasType]
  | some m =>
    simp [evalCall, evalTopo, h1, h2, hagg1, hagg2, htopo, hf, hm, argsTypeCheck, gg, Val.hasType,
      FunRow.holdsAll, hp, relateWith, h3, Pattern.matches]

/-- A wrongly typed argument is an error (10.9.1). -/
theorem type_error {Dbl : Type} (O : GeometryOracle Dbl) (rd : Reading) (a : GeomLit) :
    evalCall O rd "sfEquals" [.geom a, .int 3] = none := by
  have h1 : findSig "sfEquals" = some ⟨"sfEquals", gg, .boolean, "11.3"⟩ := by decide
  simp [evalCall, h1, argsTypeCheck, gg, Val.hasType]

end Owl2Verify.SemWeb.Full.GeoSparql
