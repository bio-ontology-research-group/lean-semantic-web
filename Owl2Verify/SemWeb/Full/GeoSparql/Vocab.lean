import Owl2Verify.SemWeb.Full.GeoSparql.Basic
/-!
# OGC GeoSPARQL 1.1: the ontology (classes, properties, datatypes)

Sections 8.2, 8.3, 8.4 (Core), 9.2-9.4 (relation properties, from the Domain/Range column of
Tables 2-4), 10.6, 10.7, 10.8 (Geometry Extension), 12.3.1 (Simple Features class hierarchy),
12.4.1 (GML class IRI pattern).

Two versions of the ontology are transcribed:
* `docTerms`: the Turtle snippets printed in the document (and, for the 24 relation properties
  whose Turtle is not printed, the domain and range of Tables 2-4);
* `ttlTerms`: the ontology file `geo.ttl` released with 1.1 (git tag `1.1.0-ghpages`,
  `geosparql11/geo.ttl`), structural axioms and preferred labels.

`skos:definition` is transcribed for the document version; `skos:note`, `skos:scopeNote`,
`skos:example`, `rdfs:isDefinedBy` and `rdfs:seeAlso` are not (they carry no formal content;
"simplified" in the coverage table).

The OWL/RDFS meaning of the axiom forms used is given by `Axiom.sat` over an abstract
interpretation, and a few consequences are proved.
-/
namespace Owl2Verify.SemWeb.Full.GeoSparql

/-- One vocabulary term with the axioms the document or ontology states about it.  Names are
prefixed (`geo:Feature`). -/
structure Term where
  name : String
  types : List String := []
  subClassOf : List String := []
  subPropertyOf : List String := []
  domain : List String := []
  range : List String := []
  disjointWith : List String := []
  /-- `rdfs:subClassOf [ a owl:Restriction ; owl:allValuesFrom C ; owl:onProperty rdfs:member ]` -/
  memberAllValuesFrom : List String := []
  equivalentProperty : List String := []
  prefLabel : String := ""
  definition : String := ""
  deriving Repr, DecidableEq

/-- Structural prefix / suffix tests (the `String` library versions do not reduce in `decide`). -/
def hasPrefix (s p : String) : Bool := p.toList.isPrefixOf s.toList
def hasSuffix (s p : String) : Bool := p.toList.reverse.isPrefixOf s.toList.reverse
def dropChars (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

def clsTypes : List String := ["rdfs:Class", "owl:Class"]
def objProp : List String := ["rdf:Property", "owl:ObjectProperty"]
def dataProp : List String := ["rdf:Property", "owl:DatatypeProperty"]

/-! ## The document's version -/

/-- 8.2 Classes (8.2.1-8.2.4) and 10.6 (10.6.1-10.6.2). -/
def docClasses : List Term :=
  [ { name := "geo:SpatialObject", types := clsTypes, prefLabel := "Spatial Object",
      definition := "Anything spatial (being or having a shape, position or an extent)." },
    { name := "geo:Feature", types := clsTypes, subClassOf := ["geo:SpatialObject"],
      disjointWith := ["geo:Geometry"], prefLabel := "Feature",
      definition := "A discrete spatial phenomenon in a universe of discourse." },
    { name := "geo:SpatialObjectCollection", types := ["owl:Class"],
      subClassOf := ["rdfs:Container"], memberAllValuesFrom := ["geo:SpatialObject"],
      prefLabel := "Spatial Object Collection",
      definition := "A collection of individual Spatial Objects." },
    { name := "geo:FeatureCollection", types := ["owl:Class"],
      subClassOf := ["geo:SpatialObjectCollection"], memberAllValuesFrom := ["geo:Feature"],
      prefLabel := "Feature Collection", definition := "A collection of individual Features." },
    { name := "geo:Geometry", types := clsTypes, subClassOf := ["geo:SpatialObject"],
      disjointWith := ["geo:Feature"], prefLabel := "Geometry",
      definition := "A coherent set of direct positions in space. The positions are held within a Spatial Reference System (SRS)." },
    { name := "geo:GeometryCollection", types := ["owl:Class"],
      subClassOf := ["geo:SpatialObjectCollection"], memberAllValuesFrom := ["geo:Geometry"],
      prefLabel := "Geometry Collection", definition := "A collection of individual Geometries." } ]

/-- 8.3 Standard properties for `geo:SpatialObject` (8.3.1-8.3.10). -/
def docSizeProps : List Term :=
  [ { name := "geo:hasSize", types := objProp, domain := ["geo:SpatialObject"],
      prefLabel := "has size",
      definition := "Subproperties of this property are used to indicate the size of a Spatial Object as a measurement or estimate of one or more dimensions of the Spatial Object's spatial presence." },
    { name := "geo:hasMetricSize", types := dataProp, domain := ["geo:SpatialObject"],
      range := ["xsd:double"], prefLabel := "has metric size",
      definition := "Subproperties of this property are used to indicate the size of a Spatial Object, as a measurement or estimate of one or more dimensions of the Spatial Object's spatial presence. Units are always metric (meter, square meter or cubic meter)." },
    { name := "geo:hasLength", types := objProp, subPropertyOf := ["geo:hasSize"],
      domain := ["geo:SpatialObject"], prefLabel := "has length",
      definition := "The length of a Spatial Object." },
    { name := "geo:hasMetricLength", types := dataProp, subPropertyOf := ["geo:hasMetricSize"],
      domain := ["geo:SpatialObject"], range := ["xsd:double"], prefLabel := "has length in meters",
      definition := "The length of a Spatial Object in meters." },
    { name := "geo:hasPerimeterLength", types := objProp, subPropertyOf := ["geo:hasSize"],
      prefLabel := "has perimeter length",
      definition := "The length of the perimeter of a Spatial Object." },
    { name := "geo:hasMetricPerimeterLength", types := dataProp,
      subPropertyOf := ["geo:hasMetricSize"], domain := ["geo:SpatialObject"],
      range := ["xsd:double"], prefLabel := "has perimeter length in meters",
      definition := "The length of the perimeter of a Spatial Object in meters." },
    { name := "geo:hasArea", types := objProp, subPropertyOf := ["geo:hasSize"],
      domain := ["geo:SpatialObject"], prefLabel := "has area",
      definition := "The area of a Spatial Object." },
    { name := "geo:hasMetricArea", types := dataProp, subPropertyOf := ["geo:hasMetricSize"],
      domain := ["geo:SpatialObject"], range := ["xsd:double"], prefLabel := "has area in meters",
      definition := "The area of a Spatial Object in square meters." },
    { name := "geo:hasVolume", types := objProp, subPropertyOf := ["geo:hasSize"],
      domain := ["geo:SpatialObject"], prefLabel := "has volume",
      definition := "The volume of a three-dimensional Spatial Object." },
    { name := "geo:hasMetricVolume", types := dataProp, subPropertyOf := ["geo:hasMetricSize"],
      domain := ["geo:SpatialObject"], range := ["xsd:double"], prefLabel := "has area in meters",
      definition := "The volume of a Spatial Object in cubic meters." } ]

/-- 8.4 Standard properties for `geo:Feature` (8.4.1-8.4.4). -/
def docFeatureProps : List Term :=
  [ { name := "geo:hasGeometry", types := objProp, domain := ["geo:Feature"],
      range := ["geo:Geometry"], prefLabel := "has Geometry",
      definition := "A spatial representation for a given Feature." },
    { name := "geo:hasDefaultGeometry", types := objProp, subPropertyOf := ["geo:hasGeometry"],
      domain := ["geo:Feature"], range := ["geo:Geometry"], prefLabel := "has Default Geometry",
      definition := "The default geometry to be used in spatial calculations, usually the most detailed geometry." },
    { name := "geo:hasBoundingBox", types := objProp, subPropertyOf := ["geo:hasGeometry"],
      domain := ["geo:Feature"], range := ["geo:Geometry"], prefLabel := "has bounding box",
      definition := "The minimum or smallest bounding or enclosing box of a given Feature." },
    { name := "geo:hasCentroid", types := objProp, subPropertyOf := ["geo:hasGeometry"],
      domain := ["geo:Feature"], range := ["geo:Geometry"], prefLabel := "has centroid",
      definition := "The arithmetic mean position of all the geometry points of a given Feature." } ]

/-- 10.7 Standard properties for `geo:Geometry` (10.7.1-10.7.10). -/
def docGeometryProps : List Term :=
  [ { name := "geo:dimension", types := dataProp, domain := ["geo:Geometry"],
      range := ["xsd:integer"], prefLabel := "dimension",
      definition := "The topological dimension of this geometric object, which must be less than or equal to the coordinate dimension. In non-homogeneous collections, this is the largest topological dimension of the contained objects." },
    { name := "geo:coordinateDimension", types := dataProp, domain := ["geo:Geometry"],
      range := ["xsd:integer"], prefLabel := "coordinate dimension",
      definition := "The number of measurements or axes needed to describe the position of this Geometry in a coordinate system." },
    { name := "geo:spatialDimension", types := dataProp, domain := ["geo:Geometry"],
      range := ["xsd:integer"], prefLabel := "spatial dimension",
      definition := "The number of measurements or axes needed to describe the spatial position of this Geometry in a coordinate system." },
    { name := "geo:hasSpatialResolution", types := objProp, domain := ["geo:Geometry"],
      prefLabel := "has spatial resolution", definition := "The spatial resolution of a Geometry" },
    { name := "geo:hasMetricSpatialResolution", types := objProp, domain := ["geo:Geometry"],
      range := ["xsd:double"], prefLabel := "has spatial resolution in meters",
      definition := "The spatial resolution of a Geometry in meters." },
    { name := "geo:hasSpatialAccuracy", types := objProp, domain := ["geo:Geometry"],
      prefLabel := "has spatial accuracy",
      definition := "The positional accuracy of the coordinates of a Geometry." },
    { name := "geo:hasMetricSpatialAccuracy", types := objProp, domain := ["geo:Geometry"],
      range := ["xsd:double"], prefLabel := "has spatial accuracy in meters",
      definition := "The positional accuracy of the coordinates of a Geometry in meters." },
    { name := "geo:isEmpty", types := dataProp, domain := ["geo:Geometry"],
      range := ["xsd:boolean"], prefLabel := "is empty",
      definition := "(true) if this geometric object is the empty Geometry. If true, then this geometric object represents the empty point set for the coordinate space." },
    { name := "geo:isSimple", types := dataProp, domain := ["geo:Geometry"],
      range := ["xsd:boolean"], prefLabel := "is simple",
      definition := "(true) if this geometric object has no anomalous geometric points, such as self intersection or self tangency." },
    { name := "geo:hasSerialization", types := dataProp, domain := ["geo:Geometry"],
      range := ["rdfs:Literal"], prefLabel := "has serialization",
      definition := "Connects a Geometry object with its text-based serialization." } ]

/-- 10.8 Geometry serializations: five datatypes (10.8.x.1) and five properties (10.8.x.2). -/
def docSerializationTerms : List Term :=
  [ { name := "geo:wktLiteral", types := ["rdfs:Datatype"], prefLabel := "Well-known Text literal",
      definition := "A Well-known Text serialization of a Geometry object." },
    { name := "geo:asWKT", types := dataProp, subPropertyOf := ["geo:hasSerialization"],
      domain := ["geo:Geometry"], range := ["geo:wktLiteral"], prefLabel := "as WKT",
      definition := "The WKT serialization of a Geometry." },
    { name := "geo:gmlLiteral", types := ["rdfs:Datatype"], prefLabel := "GML literal",
      definition := "The datatype of GML literal values" },
    { name := "geo:asGML", types := ["rdf:Property"], subPropertyOf := ["geo:hasSerialization"],
      domain := ["geo:Geometry"], range := ["geo:gmlLiteral"], prefLabel := "as GML",
      definition := "The GML serialization of a Geometry." },
    { name := "geo:geoJSONLiteral", types := ["rdfs:Datatype"], prefLabel := "GeoJSON Literal",
      definition := "A GeoJSON serialization of a Geometry object." },
    { name := "geo:asGeoJSON", types := dataProp, subPropertyOf := ["geo:hasSerialization"],
      domain := ["geo:Geometry"], range := ["geo:geoJSONLiteral"], prefLabel := "as GeoJSON",
      definition := "The GeoJSON serialization of a Geometry." },
    { name := "geo:kmlLiteral", types := ["rdfs:Datatype"], prefLabel := "KML Literal",
      definition := "A KML serialization of a Geometry object." },
    { name := "geo:asKML", types := dataProp, subPropertyOf := ["geo:hasSerialization"],
      domain := ["geo:Geometry"], range := ["geo:kmlLiteral"], prefLabel := "as KML",
      definition := "The KML serialization of a Geometry." },
    { name := "geo:dggsLiteral", types := ["rdfs:Datatype"], prefLabel := "DGGS Literal",
      definition := "A textual serialization of a Discrete Global Grid System (DGGS) Geometry object." },
    { name := "geo:asDGGS", types := dataProp, subPropertyOf := ["geo:hasSerialization"],
      domain := ["geo:Geometry"], range := ["geo:dggsLiteral"], prefLabel := "as DGGS",
      definition := "A DGGS serialization of a Geometry." } ]

/-- 9.2-9.4: the 24 relation properties.  The document prints no Turtle for them; Tables 2-4 give
"Domain/Range geo:SpatialObject" and the relation name. -/
def relationTerm (iri label : String) (types : List String) (equiv : List String) : Term :=
  { name := "geo:" ++ iri, types := types, domain := ["geo:SpatialObject"],
    range := ["geo:SpatialObject"], equivalentProperty := equiv, prefLabel := label }

def relationNames : List (String × String) :=
  [ ("sfEquals", "equals"), ("sfDisjoint", "disjoint"), ("sfIntersects", "intersects"),
    ("sfTouches", "touches"), ("sfWithin", "within"), ("sfContains", "contains"),
    ("sfOverlaps", "overlaps"), ("sfCrosses", "crosses"),
    ("ehEquals", "equals"), ("ehDisjoint", "disjoint"), ("ehMeet", "meet"), ("ehOverlap", "overlap"),
    ("ehCovers", "covers"), ("ehCoveredBy", "covered by"), ("ehInside", "inside"),
    ("ehContains", "contains"),
    ("rcc8eq", "equals"), ("rcc8dc", "disconnected"), ("rcc8ec", "externally connected"),
    ("rcc8po", "partially overlapping"), ("rcc8tppi", "tangential proper part inverse"),
    ("rcc8tpp", "tangential proper part"), ("rcc8ntpp", "non-tangential proper part"),
    ("rcc8ntppi", "non-tangential proper part inverse") ]

def docRelationTerms : List Term := relationNames.map fun (i, l) => relationTerm i l [] []

def docTerms : List Term :=
  docClasses ++ docSizeProps ++ docFeatureProps ++ docGeometryProps ++ docSerializationTerms ++
    docRelationTerms

theorem docTerms_count : docTerms.length = 64 := by decide

theorem docTerms_names_nodup : (docTerms.map (·.name)).Nodup := by decide

/-! ## The ontology file `geo.ttl` (1.1 release) -/

/-- Replace fields of a document term by the ontology-file values. -/
def ttlTerms : List Term :=
  let equivOf (n : String) : List String :=
    match n with
    | "sfDisjoint" => ["geo:ehDisjoint"] | "ehDisjoint" => ["geo:sfDisjoint"]
    | "sfEquals" => ["geo:ehEquals"] | "ehEquals" => ["geo:sfEquals"]
    | "sfTouches" => ["geo:ehMeet"] | "ehMeet" => ["geo:sfTouches"]
    | _ => []
  let fix (t : Term) : Term :=
    match t.name with
    | "geo:SpatialObjectCollection" => { t with types := clsTypes, definition := "" }
    | "geo:FeatureCollection" => { t with types := clsTypes, definition := "" }
    | "geo:GeometryCollection" => { t with types := clsTypes, definition := "" }
    | "geo:Geometry" => { t with disjointWith := [], definition := "" }
    | "geo:hasPerimeterLength" => { t with domain := ["geo:SpatialObject"], definition := "" }
    | "geo:hasMetricSpatialResolution" => { t with types := dataProp, definition := "" }
    | "geo:hasMetricSpatialAccuracy" => { t with types := dataProp, definition := "" }
    | "geo:asGML" => { t with types := dataProp, definition := "" }
    | "geo:hasGeometry" => { t with prefLabel := "has geometry", definition := "" }
    | "geo:hasDefaultGeometry" =>
      { t with prefLabel := "has default geometry", equivalentProperty := ["geo:defaultGeometry"],
               definition := "" }
    | "geo:wktLiteral" => { t with prefLabel := "Well-known Text Literal", definition := "" }
    | "geo:gmlLiteral" => { t with prefLabel := "GML Literal", definition := "" }
    | "geo:hasMetricArea" => { t with prefLabel := "has area in square meters", definition := "" }
    | "geo:hasMetricVolume" => { t with prefLabel := "has volume in cubic meters", definition := "" }
    | n =>
      if hasPrefix n "geo:sf" || hasPrefix n "geo:eh" || hasPrefix n "geo:rcc8" then
        { t with types := objProp, equivalentProperty := equivOf (dropChars n 4), definition := "" }
      else { t with definition := "" }
  docTerms.map fix ++
    [ { name := "geo:defaultGeometry", types := objProp, subPropertyOf := ["geo:hasGeometry"],
        domain := ["geo:Feature"], range := ["geo:Geometry"],
        equivalentProperty := ["geo:hasDefaultGeometry"], prefLabel := "default geometry" } ]

/-- Field-by-field differences (ignoring definitions) between the document and the ontology file. -/
def termDiff (a b : Term) : List String :=
  (if a.types != b.types then ["types"] else []) ++
  (if a.subClassOf != b.subClassOf then ["subClassOf"] else []) ++
  (if a.subPropertyOf != b.subPropertyOf then ["subPropertyOf"] else []) ++
  (if a.domain != b.domain then ["domain"] else []) ++
  (if a.range != b.range then ["range"] else []) ++
  (if a.disjointWith != b.disjointWith then ["disjointWith"] else []) ++
  (if a.memberAllValuesFrom != b.memberAllValuesFrom then ["allValuesFrom"] else []) ++
  (if a.equivalentProperty != b.equivalentProperty then ["equivalentProperty"] else []) ++
  (if a.prefLabel != b.prefLabel then ["prefLabel"] else [])

def docVsTtl : List (String × List String) :=
  (docTerms.filterMap fun a =>
    match ttlTerms.find? (·.name == a.name) with
    | none => some (a.name, ["missing in ttl"])
    | some b => let d := termDiff a b; if d.isEmpty then none else some (a.name, d)) ++
  (ttlTerms.filterMap fun b =>
    if docTerms.any (·.name == b.name) then none else some (b.name, ["missing in document"]))

/-- The differences between the printed ontology and the released file (Observations 3-6). -/
theorem doc_vs_ttl :
    docVsTtl =
      [ ("geo:SpatialObjectCollection", ["types"]), ("geo:FeatureCollection", ["types"]),
        ("geo:Geometry", ["disjointWith"]), ("geo:GeometryCollection", ["types"]),
        ("geo:hasPerimeterLength", ["domain"]), ("geo:hasMetricArea", ["prefLabel"]),
        ("geo:hasMetricVolume", ["prefLabel"]), ("geo:hasGeometry", ["prefLabel"]),
        ("geo:hasDefaultGeometry", ["equivalentProperty", "prefLabel"]),
        ("geo:hasMetricSpatialResolution", ["types"]), ("geo:hasMetricSpatialAccuracy", ["types"]),
        ("geo:wktLiteral", ["prefLabel"]), ("geo:gmlLiteral", ["prefLabel"]),
        ("geo:asGML", ["types"]),
        ("geo:sfEquals", ["types", "equivalentProperty"]),
        ("geo:sfDisjoint", ["types", "equivalentProperty"]), ("geo:sfIntersects", ["types"]),
        ("geo:sfTouches", ["types", "equivalentProperty"]), ("geo:sfWithin", ["types"]),
        ("geo:sfContains", ["types"]), ("geo:sfOverlaps", ["types"]), ("geo:sfCrosses", ["types"]),
        ("geo:ehEquals", ["types", "equivalentProperty"]),
        ("geo:ehDisjoint", ["types", "equivalentProperty"]),
        ("geo:ehMeet", ["types", "equivalentProperty"]), ("geo:ehOverlap", ["types"]),
        ("geo:ehCovers", ["types"]), ("geo:ehCoveredBy", ["types"]), ("geo:ehInside", ["types"]),
        ("geo:ehContains", ["types"]),
        ("geo:rcc8eq", ["types"]), ("geo:rcc8dc", ["types"]), ("geo:rcc8ec", ["types"]),
        ("geo:rcc8po", ["types"]), ("geo:rcc8tppi", ["types"]), ("geo:rcc8tpp", ["types"]),
        ("geo:rcc8ntpp", ["types"]), ("geo:rcc8ntppi", ["types"]),
        ("geo:defaultGeometry", ["missing in document"]) ] := by decide

/-! ## Checks stated or relied on by the text -/

/-- 8.3.1 "GeoSPARQL 1.1 defines the following subproperties of this property: geo:hasLength,
geo:hasPerimterLength, geo:hasArea and geo:hasVolume." and 8.3.2 likewise for the metric ones. -/
theorem size_subproperties :
    (docTerms.filter (·.subPropertyOf == ["geo:hasSize"])).map (·.name) =
      ["geo:hasLength", "geo:hasPerimeterLength", "geo:hasArea", "geo:hasVolume"] ∧
    (docTerms.filter (·.subPropertyOf == ["geo:hasMetricSize"])).map (·.name) =
      ["geo:hasMetricLength", "geo:hasMetricPerimeterLength", "geo:hasMetricArea",
       "geo:hasMetricVolume"] := by decide

/-- 10.7.10 NOTE: the serialization properties are the sub-properties of `geo:hasSerialization`. -/
def serializationProps : List String :=
  (docTerms.filter (·.subPropertyOf == ["geo:hasSerialization"])).map (·.name)

theorem serializationProps_eq :
    serializationProps = ["geo:asWKT", "geo:asGML", "geo:asGeoJSON", "geo:asKML", "geo:asDGGS"] := by
  decide

/-- Datatype names used as ranges. -/
def isDatatypeName (s : String) : Bool :=
  hasPrefix s "xsd:" || s == "rdfs:Literal" || hasSuffix s "Literal"

/-- OWL 2 DL typing: an object property must not have a datatype range, a datatype property must
not have a class range. -/
def typingClashes (ts : List Term) : List String :=
  (ts.filter fun t =>
    (t.types.contains "owl:ObjectProperty" && t.range.any isDatatypeName) ||
    (t.types.contains "owl:DatatypeProperty" && t.range.any (fun r => !isDatatypeName r))).map
    (·.name)

/-- In the document, `geo:hasMetricSpatialResolution` and `geo:hasMetricSpatialAccuracy` are
object properties with range `xsd:double` (Observation 4); the ontology file fixed this. -/
theorem typing_clashes :
    typingClashes docTerms = ["geo:hasMetricSpatialResolution", "geo:hasMetricSpatialAccuracy"] ∧
    typingClashes ttlTerms = [] := by decide

/-- Properties typed neither as object nor as datatype property (only `rdf:Property`). -/
theorem untyped_properties :
    (docTerms.filter fun t => t.types == ["rdf:Property"]).map (·.name) = ["geo:asGML"] := by decide

/-! ## 12.3.1 Simple Features geometry class hierarchy and 12.4.1 GML class IRIs -/

/-- 12.3.1 "The following list gives the class hierarchy with each indented item being a subclass of
the item in the line above."  (child, parent) pairs, verbatim. -/
def sfHierarchy : List (String × String) :=
  [ ("sf:Geometry", "geo:Geometry"),
    ("sf:Curve", "sf:Geometry"), ("sf:LineString", "sf:Curve"), ("sf:Line", "sf:LineString"),
    ("sf:LinearRing", "sf:LineString"),
    ("sf:GeometryCollection", "sf:Geometry"), ("sf:MultiCurve", "sf:GeometryCollection"),
    ("sf:MultiLineString", "sf:MultiCurve"), ("sf:MultiPoint", "sf:GeometryCollection"),
    ("sf:MultiSurface", "sf:GeometryCollection"), ("sf:MultiPolygon", "sf:MultiSurface"),
    ("sf:Point", "sf:Geometry"),
    ("sf:Surface", "sf:Geometry"), ("sf:Polygon", "sf:Surface"), ("sf:Envelope", "sf:Polygon"),
    ("sf:Triangle", "sf:Polygon"), ("sf:PolyhedralSurface", "sf:Surface"),
    ("sf:TIN", "sf:PolyhedralSurface") ]

/-- Ancestors by bounded iteration (fuel = number of edges suffices, the hierarchy is a tree). -/
def sfAncestors (fuel : Nat) (c : String) : List String :=
  match fuel with
  | 0 => []
  | n + 1 =>
    match sfHierarchy.find? (·.1 == c) with
    | none => []
    | some (_, p) => p :: sfAncestors n p

/-- Every SF class is a subclass of `geo:Geometry`, hence of `geo:SpatialObject`. -/
theorem sf_classes_are_geometries :
    sfHierarchy.all fun (c, _) => (sfAncestors sfHierarchy.length c).contains "geo:Geometry" := by
  decide

/-- 12.3.1 example: `sf:Polygon rdfs:subClassOf sf:Surface`, agreeing with the list. -/
theorem sf_polygon_example : sfHierarchy.contains ("sf:Polygon", "sf:Surface") := by decide

/-- 12.3.1 "constructing IRIs for geometry classes using the following pattern:
http://www.opengis.net/ont/sf#{geometry class}" -/
def sfClassIri (c : String) : String := sfNS ++ c

/-- 12.4.1 "http://www.opengis.net/ont/gml#{GML Element}" -/
def gmlClassIri (e : String) : String := gmlNS ++ e

theorem sf_prefix_agrees : expand "sf" "Polygon" = some (sfClassIri "Polygon") := by decide
theorem gml_prefix_agrees : expand "gml" "Polygon" = some (gmlClassIri "Polygon") := by decide

/-- 10.2 NOTE: "There is no RDF/ontology relationship between this geo:GeometryCollection class and
the Simple Features Vocabulary's sf:GeometryCollection class". -/
theorem no_link_geometry_collections :
    !(sfHierarchy.any fun (c, p) => (c == "sf:GeometryCollection" && p == "geo:GeometryCollection") ||
        (c == "geo:GeometryCollection")) := by decide

/-! ## Meaning of the axiom forms (RDFS / OWL) and consequences -/

/-- The axiom forms used by the ontology. -/
inductive Axiom where
  | subClass (c d : String)
  | subProp (p q : String)
  | domain (p c : String)
  | range (p c : String)
  | disjoint (c d : String)
  | memberAll (c d : String)
  | equivProp (p q : String)
  | objectProp (p : String)
  | datatypeProp (p : String)
  deriving DecidableEq, Repr

def Term.axioms (t : Term) : List Axiom :=
  t.subClassOf.map (.subClass t.name) ++ t.subPropertyOf.map (.subProp t.name) ++
  t.domain.map (.domain t.name) ++ t.range.map (.range t.name) ++
  t.disjointWith.map (.disjoint t.name) ++ t.memberAllValuesFrom.map (.memberAll t.name) ++
  t.equivalentProperty.map (.equivProp t.name) ++
  (if t.types.contains "owl:ObjectProperty" then [.objectProp t.name] else []) ++
  (if t.types.contains "owl:DatatypeProperty" then [.datatypeProp t.name] else [])

def axiomsOf (ts : List Term) : List Axiom := ts.flatMap Term.axioms

/-- An interpretation: class and property extensions over a domain `D`, with literal values a
subset of `D` (`isLit`).  Datatype names are classes of literal values. -/
structure Interp (D : Type) where
  cls : String → D → Prop
  prop : String → D → D → Prop
  isLit : D → Prop
  /-- datatype classes contain only literal values -/
  dt_lit : ∀ c x, isDatatypeName c = true → cls c x → isLit x

/-- RDFS/OWL meaning.  `objectProp`/`datatypeProp` are read with the OWL 2 DL separation of
individuals and literal values (`dlTyping`); without it they are vacuous (RDF-based reading). -/
def Axiom.sat {D : Type} (I : Interp D) (dlTyping : Bool) : Axiom → Prop
  | .subClass c d => ∀ x, I.cls c x → I.cls d x
  | .subProp p q => ∀ x y, I.prop p x y → I.prop q x y
  | .domain p c => ∀ x y, I.prop p x y → I.cls c x
  | .range p c => ∀ x y, I.prop p x y → I.cls c y
  | .disjoint c d => ∀ x, ¬ (I.cls c x ∧ I.cls d x)
  | .memberAll c d => ∀ x y, I.cls c x → I.prop "rdfs:member" x y → I.cls d y
  | .equivProp p q => ∀ x y, I.prop p x y ↔ I.prop q x y
  | .objectProp p => dlTyping = true → ∀ x y, I.prop p x y → ¬ I.isLit y
  | .datatypeProp p => dlTyping = true → ∀ x y, I.prop p x y → I.isLit y

def Sat {D : Type} (I : Interp D) (dl : Bool) (ts : List Term) : Prop :=
  ∀ a ∈ axiomsOf ts, a.sat I dl

section consequences
variable {D : Type} (I : Interp D) (dl : Bool)

/-- 8.2.2 / 10.6.1 `owl:disjointWith`: nothing is both a Feature and a Geometry. -/
theorem feature_geometry_disjoint (h : Sat I dl docTerms) (x : D) :
    ¬ (I.cls "geo:Feature" x ∧ I.cls "geo:Geometry" x) :=
  h (.disjoint "geo:Feature" "geo:Geometry") (by decide) x

/-- 8.4.2: a default-geometry link makes its subject a Feature and its object a Geometry, both
Spatial Objects, and is also a `geo:hasGeometry` link. -/
theorem hasDefaultGeometry_consequences (h : Sat I dl docTerms) (x y : D)
    (hxy : I.prop "geo:hasDefaultGeometry" x y) :
    I.cls "geo:Feature" x ∧ I.cls "geo:Geometry" y ∧ I.cls "geo:SpatialObject" x ∧
    I.cls "geo:SpatialObject" y ∧ I.prop "geo:hasGeometry" x y := by
  have hd := h (.domain "geo:hasDefaultGeometry" "geo:Feature") (by decide) x y hxy
  have hr := h (.range "geo:hasDefaultGeometry" "geo:Geometry") (by decide) x y hxy
  have hs1 := h (.subClass "geo:Feature" "geo:SpatialObject") (by decide) x hd
  have hs2 := h (.subClass "geo:Geometry" "geo:SpatialObject") (by decide) y hr
  have hp := h (.subProp "geo:hasDefaultGeometry" "geo:hasGeometry") (by decide) x y hxy
  exact ⟨hd, hr, hs1, hs2, hp⟩

/-- A feature is never its own geometry. -/
theorem feature_not_own_geometry (h : Sat I dl docTerms) (x : D) :
    ¬ I.prop "geo:hasGeometry" x x := by
  intro hx
  have hd := h (.domain "geo:hasGeometry" "geo:Feature") (by decide) x x hx
  have hr := h (.range "geo:hasGeometry" "geo:Geometry") (by decide) x x hx
  exact feature_geometry_disjoint I dl h x ⟨hd, hr⟩

/-- 8.2.4: members of a Feature Collection are Features (and, via 8.2.3, Spatial Objects). -/
theorem featureCollection_members (h : Sat I dl docTerms) (c m : D)
    (hc : I.cls "geo:FeatureCollection" c) (hm : I.prop "rdfs:member" c m) :
    I.cls "geo:Feature" m ∧ I.cls "geo:SpatialObject" m :=
  ⟨h (.memberAll "geo:FeatureCollection" "geo:Feature") (by decide) c m hc hm,
   h (.memberAll "geo:SpatialObjectCollection" "geo:SpatialObject") (by decide) c m
     (h (.subClass "geo:FeatureCollection" "geo:SpatialObjectCollection") (by decide) c hc) hm⟩

/-- A Feature Collection and a Geometry Collection with a common member cannot both hold (the member
would be a Feature and a Geometry). -/
theorem collections_no_common_member (h : Sat I dl docTerms) (c d m : D)
    (hc : I.cls "geo:FeatureCollection" c) (hd : I.cls "geo:GeometryCollection" d)
    (hcm : I.prop "rdfs:member" c m) (hdm : I.prop "rdfs:member" d m) : False :=
  feature_geometry_disjoint I dl h m
    ⟨h (.memberAll "geo:FeatureCollection" "geo:Feature") (by decide) c m hc hcm,
     h (.memberAll "geo:GeometryCollection" "geo:Geometry") (by decide) d m hd hdm⟩

/-- Under the OWL 2 DL reading, the document's typing of `geo:hasMetricSpatialResolution` makes
every use of it unsatisfiable: its values would be `xsd:double` literals and not literals. -/
theorem doc_metric_resolution_unusable (h : Sat I true docTerms) (x y : D) :
    ¬ I.prop "geo:hasMetricSpatialResolution" x y := by
  intro hxy
  have hr := h (.range "geo:hasMetricSpatialResolution" "xsd:double") (by decide) x y hxy
  have ho := h (.objectProp "geo:hasMetricSpatialResolution") (by decide) rfl x y hxy
  exact ho (I.dt_lit _ _ (by decide) hr)

theorem doc_metric_accuracy_unusable (h : Sat I true docTerms) (x y : D) :
    ¬ I.prop "geo:hasMetricSpatialAccuracy" x y := by
  intro hxy
  have hr := h (.range "geo:hasMetricSpatialAccuracy" "xsd:double") (by decide) x y hxy
  have ho := h (.objectProp "geo:hasMetricSpatialAccuracy") (by decide) rfl x y hxy
  exact ho (I.dt_lit _ _ (by decide) hr)

/-- The ontology file's `owl:equivalentProperty sfTouches ≡ ehMeet`. -/
theorem ttl_touches_meet (h : Sat I dl ttlTerms) (x y : D) :
    I.prop "geo:sfTouches" x y ↔ I.prop "geo:ehMeet" x y :=
  h (.equivProp "geo:sfTouches" "geo:ehMeet") (by decide) x y

end consequences

/-- The OWL 2 DL typing axioms are satisfiable together with a use of
`geo:hasMetricSpatialResolution` in the ontology file's version: a one-triple model over `Bool`
(`true` is a Geometry, `false` an `xsd:double` value). -/
def ttlModel : Interp Bool where
  cls c x := if x then (c = "geo:Geometry" ∨ c = "geo:SpatialObject") else isDatatypeName c = true
  prop p x y := (p = "geo:hasMetricSpatialResolution" ∧ x = true ∧ y = false)
  isLit x := x = false
  dt_lit c x hc hx := by
    cases x
    · simp_all
    · simp only [ite_true] at hx
      rcases hx with rfl | rfl <;> revert hc <;> decide

private def isGS (c : String) : Bool := c == "geo:Geometry" || c == "geo:SpatialObject"
private abbrev mR : String := "geo:hasMetricSpatialResolution"

/-- A Boolean check of one axiom in `ttlModel`. -/
def ttlModelCheck : Axiom → Bool
  | .subClass c d => (!isGS c || isGS d) && (!isDatatypeName c || isDatatypeName d)
  | .subProp p q => p != mR || q == mR
  | .domain p c => p != mR || isGS c
  | .range p c => p != mR || isDatatypeName c
  | .disjoint c d => !(isGS c && isGS d) && !(isDatatypeName c && isDatatypeName d)
  | .memberAll _ _ => true
  | .equivProp p q => (p == mR) == (q == mR)
  | .objectProp p => p != mR
  | .datatypeProp _ => true

theorem ttlModelCheck_sound (a : Axiom) (h : ttlModelCheck a = true) : a.sat ttlModel true := by
  cases a with
  | subClass c d =>
    simp only [ttlModelCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    intro x hx
    cases x <;> simp only [ttlModel, isGS, Bool.or_eq_true, beq_iff_eq] at hx h ⊢
    · rcases h.2 with h2 | h2 <;> simp_all
    · rcases h.1 with h1 | h1 <;> simp_all
  | subProp p q =>
    simp only [ttlModelCheck, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    intro x y hxy
    simp only [ttlModel] at hxy ⊢
    rcases h with h | h <;> simp_all
  | domain p c =>
    simp only [ttlModelCheck, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    intro x y hxy
    simp only [ttlModel] at hxy ⊢
    rcases h with h | h
    · exact absurd hxy.1 h
    · rw [hxy.2.1]; simp only [isGS, Bool.or_eq_true, beq_iff_eq] at h; simpa using h
  | range p c =>
    simp only [ttlModelCheck, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    intro x y hxy
    simp only [ttlModel] at hxy ⊢
    rcases h with h | h
    · exact absurd hxy.1 h
    · rw [hxy.2.2]; simpa using h
  | disjoint c d =>
    simp only [ttlModelCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x hx
    cases x <;> simp only [ttlModel] at hx
    · simp_all
    · simp only [isGS, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      rcases hx with ⟨h1 | h1, h2 | h2⟩ <;> simp_all
  | memberAll c d =>
    intro x y _ hm
    simp [ttlModel] at hm
  | equivProp p q =>
    simp only [ttlModelCheck, beq_iff_eq] at h
    intro x y
    simp only [ttlModel]
    by_cases hp : p = mR <;> by_cases hq : q = mR <;> simp_all [mR]
  | objectProp p =>
    simp only [ttlModelCheck, bne_iff_ne, ne_eq] at h
    intro _ x y hxy
    exact absurd hxy.1 h
  | datatypeProp p =>
    intro _ x y hxy
    exact hxy.2.2

theorem ttl_metric_resolution_usable :
    Sat ttlModel true ttlTerms ∧ ttlModel.prop "geo:hasMetricSpatialResolution" true false := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩⟩
  intro a ha
  have hall : (axiomsOf ttlTerms).all ttlModelCheck = true := by decide
  exact ttlModelCheck_sound a (List.all_eq_true.mp hall a ha)

end Owl2Verify.SemWeb.Full.GeoSparql
