import Owl2Verify.SemWeb.Full.GeoSparql.Basic
/-!
# OGC GeoSPARQL 1.1: geometry literal datatypes (Section 10.8)

`geo:wktLiteral` (10.8.1.1, Req 14-17), `geo:gmlLiteral` (10.8.2.1, Req 20-22),
`geo:geoJSONLiteral` (10.8.3.1, Req 25-27), `geo:kmlLiteral` (10.8.4.1, Req 30-32) and
`geo:dggsLiteral` (10.8.5.1, Req 35-36).

What the document defines itself is translated: the ABNF prefix of WKT and DGGS literals (an
optional / required IRI in angle brackets followed by white space), the default and fixed spatial
reference systems, and the reading of the empty literal.  The geometry grammars themselves are
delegated (WKT to ISO 13249, GML to OGC 07-036, GeoJSON to RFC 7946, KML to OGC KML, DGGS data to the
DGGS named by the IRI), as is IRI syntax (RFC 3987).  They are parameters (`LexicalParams`).
-/
namespace Owl2Verify.SemWeb.Full.GeoSparql

/-- The five geometry literal datatypes ("ogc:geomLiteral indicates any one of the specific geometry
serializations datatypes defined in this Specification", Annex B.0). -/
inductive GeomDT where
  | wkt | gml | geoJSON | kml | dggs
  deriving DecidableEq, Repr

def GeomDT.all : List GeomDT := [.wkt, .gml, .geoJSON, .kml, .dggs]

def GeomDT.iri : GeomDT → String
  | .wkt => geoNS ++ "wktLiteral" | .gml => geoNS ++ "gmlLiteral"
  | .geoJSON => geoNS ++ "geoJSONLiteral" | .kml => geoNS ++ "kmlLiteral"
  | .dggs => geoNS ++ "dggsLiteral"

/-- The serialization property of each datatype (10.8.x.2). -/
def GeomDT.property : GeomDT → String
  | .wkt => "geo:asWKT" | .gml => "geo:asGML" | .geoJSON => "geo:asGeoJSON"
  | .kml => "geo:asKML" | .dggs => "geo:asDGGS"

def GeomDT.ofIri? (s : String) : Option GeomDT := GeomDT.all.find? (·.iri == s)

/-- A geometry literal: datatype and lexical form. -/
structure GeomLit where
  dt : GeomDT
  lex : String
  deriving DecidableEq, Repr

/-- The delegated grammars, as Boolean recognisers. -/
structure LexicalParams where
  /-- RFC 3987: "a valid absolute IRI" -/
  absoluteIri : String → Bool
  /-- ISO 13249: "a WKT string" (geometry-data) -/
  wktGeometry : String → Bool
  /-- OGC 07-036: "a valid element from the GML schema that implements a subtype of GM_Object";
  the first argument is the GML version string -/
  gmlElement : String → String → Bool
  /-- RFC 7946: "Geometry objects as defined in the GeoJSON specification" -/
  geoJsonGeometry : String → Bool
  /-- OGC KML: "Geometry objects as defined in the KML specification" -/
  kmlGeometry : String → Bool
  /-- "geometry data formulated according to the DGGS identified by IRI" -/
  dggsData : String → String → Bool

/-! ## ABNF of 10.8.1.1 and 10.8.5.1 -/

/-- White space for `LWSP`: "whitespace (spaces, tabs, newlines)". -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Read an IRI up to the first `>`. -/
def takeIri : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '>' :: rest, acc => some (acc.reverse, rest)
  | c :: rest, acc => takeIri rest (c :: acc)

/-- `"<" IRI ">" LWSP` with LWSP read as "one or more white space characters" (10.8.1.1 text; RFC
5234 defines LWSP as zero or more, Observation 13).  Returns the IRI and the rest. -/
def iriAndWhitespace (l : List Char) : Option (String × List Char) :=
  match l with
  | '<' :: rest => do
    let (iri, after) ← takeIri rest []
    match after with
    | c :: more => if isWs c then some (String.ofList iri, more.dropWhile isWs) else none
    | [] => none
  | _ => none

/-- The parts of a WKT literal: the optional SRS IRI and the geometry data. -/
structure WktParts where
  srs : Option String
  geometryData : String
  deriving DecidableEq, Repr

/-- 10.8.1.1 `wktLiteral ::= opt-iri-and-whitespace geometry-data`,
`opt-iri-and-space = "<" IRI ">" LWSP / ""`. -/
def parseWkt (s : String) : WktParts :=
  match iriAndWhitespace s.toList with
  | some (iri, rest) => ⟨some iri, String.ofList rest⟩
  | none => ⟨none, s⟩

/-- Req 14 (WKT Literal), with Req 17 (Empty WKT Literal): valid iff empty, or the IRI (if any) is
an absolute IRI and the rest is a WKT string. -/
def wktValid (P : LexicalParams) (s : String) : Bool :=
  s.isEmpty ||
  (let p := parseWkt s
   p.srs.all P.absoluteIri && P.wktGeometry p.geometryData)

/-- Req 15 (WKT Literal Default SRS): "The IRI <http://www.opengis.net/def/crs/OGC/1.3/CRS84> shall
be assumed as the spatial reference system for geo:wktLiteral instances that do not specify an
explicit spatial reference system IRI." -/
def wktSrs (s : String) : String := (parseWkt s).srs.getD crs84

/-- 10.8.5.1 `dggsLiteral ::= iri-and-whitespace dggs-geomety-data`,
`iri-and-whitespace = "<" IRI ">" LWSP` (the IRI is required). -/
def parseDggs (s : String) : Option (String × String) :=
  (iriAndWhitespace s.toList).map fun (i, r) => (i, String.ofList r)

/-- Req 35 with Req 36 (empty literal). -/
def dggsValid (P : LexicalParams) (s : String) : Bool :=
  s.isEmpty ||
  match parseDggs s with
  | some (iri, data) => P.absoluteIri iri && P.dggsData iri data
  | none => false

/-- Req 20 with Req 21, for a GML version. -/
def gmlValid (P : LexicalParams) (version s : String) : Bool := s.isEmpty || P.gmlElement version s

/-- Req 25 with Req 27. -/
def geoJsonValid (P : LexicalParams) (s : String) : Bool := s.isEmpty || P.geoJsonGeometry s

/-- Req 30 with Req 32. -/
def kmlValid (P : LexicalParams) (s : String) : Bool := s.isEmpty || P.kmlGeometry s

/-- Validity of any geometry literal (GML version as a parameter of the conformance class, 10.5). -/
def GeomLit.valid (P : LexicalParams) (gmlVersion : String) (l : GeomLit) : Bool :=
  match l.dt with
  | .wkt => wktValid P l.lex
  | .gml => gmlValid P gmlVersion l.lex
  | .geoJSON => geoJsonValid P l.lex
  | .kml => kmlValid P l.lex
  | .dggs => dggsValid P l.lex

/-- Req 17, 21, 27, 32, 36: "An empty ... Literal ... shall be interpreted as an empty Geometry." -/
def GeomLit.denotesEmpty (l : GeomLit) : Bool := l.lex.isEmpty

/-- The spatial reference system of a literal, where the document fixes it: WKT by Req 15, GeoJSON
by Req 26 and KML by Req 31 (always CRS84), DGGS by the IRI of Req 35 (a DGGS is a spatial
reference system, 4.2.4).  For GML the SRS is inside the XML (`srsName`), a parameter. -/
def GeomLit.srs (gmlSrs : String → Option String) (l : GeomLit) : Option String :=
  match l.dt with
  | .wkt => some (wktSrs l.lex)
  | .gml => gmlSrs l.lex
  | .geoJSON => some crs84
  | .kml => some crs84
  | .dggs => (parseDggs l.lex).map (·.1)

/-! ## The document's literal examples -/

def exWkt1 : String := "Point(-83.38 33.95)"
def exWkt2 : String := "<http://www.opengis.net/def/crs/EPSG/0/4326> Point(33.95 -83.38)"
def epsg4326 : String := "http://www.opengis.net/def/crs/EPSG/0/4326"

/-- 10.8.1.1: the first example uses the default SRS, the second EPSG 4326. -/
theorem wkt_examples_srs : wktSrs exWkt1 = crs84 ∧ wktSrs exWkt2 = epsg4326 := by decide

theorem wkt_example2_parts : parseWkt exWkt2 = ⟨some epsg4326, "Point(33.95 -83.38)"⟩ := by decide

/-- A literal with an IRI and no separating white space is not of the IRI form (the text requires
"whitespace as a separator"); it is then read as geometry data that begins with `<`. -/
theorem wkt_needs_separator :
    parseWkt "<http://www.opengis.net/def/crs/EPSG/0/4326>Point(1 2)" =
      ⟨none, "<http://www.opengis.net/def/crs/EPSG/0/4326>Point(1 2)"⟩ := by decide

/-- 10.8.5.1 example "<https://w3id.org/dggs/auspix> CELL (R3234)". -/
theorem dggs_example : parseDggs "<https://w3id.org/dggs/auspix> CELL (R3234)" =
    some ("https://w3id.org/dggs/auspix", "CELL (R3234)") := by decide

/-- Example C.2.1 literals have the IRI followed by a newline and indentation. -/
theorem wkt_newline_separator :
    parseWkt "<http://www.opengis.net/def/crs/OGC/1.3/CRS84>\n                 Point(-83.4 34.3)" =
      ⟨some crs84, "Point(-83.4 34.3)"⟩ := by decide

/-- A DGGS literal without IRI is invalid unless empty (Req 35/36). -/
theorem dggs_requires_iri (P : LexicalParams) : dggsValid P "CELL (R3234)" = false := by
  simp [dggsValid, parseDggs, iriAndWhitespace]

theorem empty_literals_valid (P : LexicalParams) (v : String) :
    ∀ d ∈ GeomDT.all, (GeomLit.mk d "").valid P v = true := by
  intro d hd
  simp [GeomDT.all] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    simp [GeomLit.valid, wktValid, gmlValid, geoJsonValid, kmlValid, dggsValid]

/-- Req 26 and Req 31: GeoJSON and KML literals are always in CRS84. -/
theorem geojson_kml_crs84 (g : String → Option String) (s : String) :
    (GeomLit.mk .geoJSON s).srs g = some crs84 ∧ (GeomLit.mk .kml s).srs g = some crs84 :=
  ⟨rfl, rfl⟩

/-! ## Req 16 Axis order -/

/-- Axis order of a spatial reference system. -/
inductive AxisOrder where
  | lonLat | latLon
  deriving DecidableEq, Repr

/-- Req 16: "Coordinate tuples within geo:wktLiteral shall be interpreted using the axis order defined
in the spatial reference system used."  The SRS registry is a parameter; the first two coordinates
are returned as (longitude, latitude). -/
def interpretPair (axisOf : String → Option AxisOrder) (srs : String) (a b : String) :
    Option (String × String) :=
  (axisOf srs).map fun | .lonLat => (a, b) | .latLon => (b, a)

/-- The two axis orders the text states: CRS84 "denotes WGS 84 longitude-latitude" and EPSG 4326 is
"a WGS 84 geodetic latitude-longitude spatial reference system". -/
def textAxisOrders (s : String) : Option AxisOrder :=
  if s == crs84 then some .lonLat else if s == epsg4326 then some .latLon else none

/-- Read the two coordinates of a `Point(x y)` geometry-data string (enough for the examples; WKT
itself is delegated). -/
def pointCoords (s : String) : Option (String × String) :=
  match s.toList with
  | 'P' :: 'o' :: 'i' :: 'n' :: 't' :: '(' :: rest =>
    match rest.reverse with
    | ')' :: inner =>
      match splitSpaces inner.reverse [] [] with
      | [a, b] => some (String.ofList a, String.ofList b)
      | _ => none
    | _ => none
  | _ => none

/-- The interpretation of a WKT point literal. -/
def wktPointLonLat (axisOf : String → Option AxisOrder) (s : String) : Option (String × String) := do
  let p := parseWkt s
  let (a, b) ← pointCoords p.geometryData
  interpretPair axisOf (p.srs.getD crs84) a b

/-- 10.8.1.1: "A second example below encodes the same point as encoded in the example above". -/
theorem wkt_examples_same_point :
    wktPointLonLat textAxisOrders exWkt1 = some ("-83.38", "33.95") ∧
    wktPointLonLat textAxisOrders exWkt2 = some ("-83.38", "33.95") := by decide

end Owl2Verify.SemWeb.Full.GeoSparql
