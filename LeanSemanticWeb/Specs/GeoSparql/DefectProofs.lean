import LeanSemanticWeb.Specs.GeoSparql.Examples
import LeanSemanticWeb.Specs.GeoSparql.Vocab

/-!
# OGC GeoSPARQL 1.1: defect statements (batch d7)

GEOSPARQL-O1, O5, O11, O12, O14, O15, O17 (observations 1, 5, 11, 12, 14, 15, 17 of the coverage
file). For O1, O5, O11 and O12 the module already holds the checks; they are restated here as
defect statements over the transcribed tables. Definitions marked HELPER are not in the module.
-/

namespace LeanSemanticWeb.Specs.GeoSparql.DefectProofs

open LeanSemanticWeb.Specs.GeoSparql

/-- GEOSPARQL-O1 (§6.2 vs §6.3): §6.3 says the prefix `eg:` is the example namespace
`http://example.com/`, but the namespace table of §6.2 has no `eg` and binds `ex` to
`http://example.com/`. -/
theorem geosparql_o1_eg_vs_ex :
    nsLookup "eg" = none ∧ nsLookup "ex" = some "http://example.com/" ∧
    "eg" ∈ placeholderPrefixes := by
  decide

/-- Term lookup by name (HELPER). -/
def findTerm (ts : List Term) (n : String) : Option Term := ts.find? (·.name == n)

/-- GEOSPARQL-O5 (§8.3 / §10.8 ontology snippets vs geo.ttl): `asGML` has no `owl:DatatypeProperty`
type in the document and has one in geo.ttl; `hasPerimeterLength` has no domain in the document and
`geo:SpatialObject` in geo.ttl; the document's label of `hasMetricVolume` is the one of
`hasMetricArea` ("has area in meters"), geo.ttl's is "has volume in cubic meters"; the collection
classes lack `rdfs:Class` in the document; `geo:defaultGeometry` is only in geo.ttl. -/
theorem geosparql_o5_doc_vs_ttl :
    ((findTerm docTerms "geo:asGML").map (·.types) = some ["rdf:Property"] ∧
     (findTerm ttlTerms "geo:asGML").map (·.types) = some ["rdf:Property", "owl:DatatypeProperty"]) ∧
    ((findTerm docTerms "geo:hasPerimeterLength").map (·.domain) = some [] ∧
     (findTerm ttlTerms "geo:hasPerimeterLength").map (·.domain) = some ["geo:SpatialObject"]) ∧
    ((findTerm docTerms "geo:hasMetricVolume").map (·.prefLabel) = some "has area in meters" ∧
     (findTerm ttlTerms "geo:hasMetricVolume").map (·.prefLabel) =
       some "has volume in cubic meters") ∧
    ((findTerm docTerms "geo:FeatureCollection").map (·.types) = some ["owl:Class"] ∧
     (findTerm ttlTerms "geo:FeatureCollection").map (·.types) = some ["rdfs:Class", "owl:Class"]) ∧
    ((findTerm docTerms "geo:defaultGeometry").isSome = false ∧
     (findTerm ttlTerms "geo:defaultGeometry").isSome = true) := by
  decide

/-- GEOSPARQL-O11 (§9.2 Table 2 vs §10.7 Table 6, crosses for line/line): the transcribed row of
Table 2 (`0********`) and the row of Table 6 (`0*T***T**`) accept different matrices; they agree
only under the geometric side condition of the module's `crosses_LL_agree`. -/
theorem geosparql_o11_crosses_LL_differ :
    cellsPatternFor ((findRel table2 "sfCrosses").map (·.cells) |>.getD []) LL = some [rowCrossLL2] ∧
    cellsPatternFor ((findFun table6 "sfCrosses").map (·.cells) |>.getD []) LL = some [rowCrossLL6] ∧
    rowCrossLL2.matches ⟨.d0, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .d2⟩ = true ∧
    rowCrossLL6.matches ⟨.d0, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .d2⟩ = false :=
  ⟨parse_crosses_LL.1, parse_crosses_LL.2, crosses_LL_differ.1, crosses_LL_differ.2⟩

/-- GEOSPARQL-O12 (geo.ttl `skos:definition` of the relations): the pattern given for `sfCrosses`
is `T*T******` (no L/L row), the pattern of `sfOverlaps` has no L/L row, alternative rows are
joined with "^", and the three relations `sfCrosses`, `sfDisjoint`, `sfOverlaps` are the ones whose
ontology-file patterns differ from the tables. -/
theorem geosparql_o12_ttl_definitions :
    ttlDefPatterns.lookup "sfCrosses" = some "T*T******" ∧
    ttlDefPatterns.lookup "sfOverlaps" = some "T*T***T**" ∧
    ttlDefPatterns.lookup "sfTouches" = some "FT******* ^ F**T***** ^ F***T****" ∧
    ttlDiff = ["sfCrosses", "sfDisjoint", "sfOverlaps"] :=
  ⟨by decide, by decide, by decide, ttl_vs_tables⟩

/-- GEOSPARQL-O14 (§10.8.5.3 geof:asDGGS): the result type is printed `geo:DggsLiteral`, which is
not the datatype of the DGGS literal (`geo:dggsLiteral`, §10.8.5.1): no geometry datatype has the
IRI of the printed name, and the transcribed `asDGGS` signature uses a result type that is not the
one the other conversion functions use for their own datatype. (The typo `dggs-geomety-data` of the
ABNF and the second ABNF of Req 36 are not covered.) -/
theorem geosparql_o14_asDGGS_result_type :
    GeomDT.ofIri? (geoNS ++ "DggsLiteral") = none ∧
    GeomDT.ofIri? (geoNS ++ "dggsLiteral") = some .dggs ∧
    (conversionSigs.find? (·.name == "asDGGS")).map (·.ret) = some ArgType.dggsLiteralCap ∧
    ArgType.dggsLiteralCap ≠ ArgType.dggsLiteral := by
  decide

/-- HELPER: RFC 7946 §3.1 (the standard Req 27 refers to): a GeoJSON Geometry object "MUST have a
member with the name "type"" whose value is one of the seven geometry type names. `members` are
the member names of the object and `typeValue` the value of its "type" member, if any. -/
def isGeoJsonGeometryObject (members : List String) (typeValue : Option String) : Bool :=
  members.contains "type" &&
  (match typeValue with
   | some t => ["Point", "MultiPoint", "LineString", "MultiLineString", "Polygon", "MultiPolygon",
                "GeometryCollection"].contains t
   | none => false)

/-- GEOSPARQL-O15 (§10.8.3 Req 27): the empty GeoJSON literal denotes the empty geometry (module:
`GeomLit.denotesEmpty`), glossed as `{"geometry": null}`, whose only member is `geometry`; it has
no member `type`, so by RFC 7946 §3.1 (HELPER `isGeoJsonGeometryObject`) it is not a geometry
object, and as a literal it is not the empty literal. -/
theorem geosparql_o15_empty_geojson :
    (GeomLit.mk .geoJSON "").denotesEmpty = true ∧
    (GeomLit.mk .geoJSON "{\"geometry\": null}").denotesEmpty = false ∧
    isGeoJsonGeometryObject ["geometry"] none = false := by
  decide

/-- HELPER (§8.3.6, §8.3.8): the requirement "the geo:dimension property's range value must be the
literal integer 2 or 3". -/
def dimensionAllowed (d : Int) : Bool := d == 2 || d == 3

/-- HELPER: the ASK queries of §8.3.6 and §8.3.8 over the list of `geo:dimension` values of the
geometries that have `geo:hasMetricPerimeterLength` / `geo:hasMetricArea`:
`ASK { ... FILTER (?d < 2) }` is true iff some value satisfies `?d < 2`. -/
def askDimensionQuery (ds : List Int) : Bool := ds.any (fun d => decide (d < 2))

/-- GEOSPARQL-O17 (§8.3.6, §8.3.8): the query "will return true if applied to a graph where this is
not the case for all Geometries" (a dimension outside 2 or 3) but `FILTER (?d < 2)` accepts a
geometry of dimension 4 (answers false although the requirement is violated); it is right for
dimension 1. -/
theorem geosparql_o17_ask_accepts_four :
    dimensionAllowed 4 = false ∧ askDimensionQuery [4] = false ∧
    dimensionAllowed 1 = false ∧ askDimensionQuery [1] = true := by
  decide

end LeanSemanticWeb.Specs.GeoSparql.DefectProofs
