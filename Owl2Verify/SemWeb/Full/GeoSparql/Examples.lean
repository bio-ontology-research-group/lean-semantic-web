import Owl2Verify.SemWeb.Full.GeoSparql.Rewrite
/-!
# OGC GeoSPARQL 1.1: the worked examples of Annex C.2 and of 8.4.2

The example data of C.2.1 is transcribed as an RDF graph.  Geometry is not computed: the oracle
`exOracle` is given the DE-9IM matrices of the pairs of example geometries the queries need.  These
matrices are *inputs* worked out by hand from the coordinates in C.2.1 (all shapes are axis-parallel
rectangles, points and one segment); the expected *results* are the result tables printed in the
document.

* C.2.2.1 (`sfContains`), C.2.2.2 (`sfWithin` with a transient polygon), C.2.2.3 (`sfTouches` with
  `geof:union`), C.2.2.4 (three nearest by `geof:distance`, set of answers only);
* C.2.3.1, the rule application of `geor:sfOverlaps`, through the RDFS closure (the data states
  `my:hasExactGeometry rdfs:subPropertyOf geo:hasDefaultGeometry`) and the query transformation;
* 8.4.2, the `geo:sfDisjoint` self-relation of a feature with two disjoint default geometries.

C.2.2.5 (min/max coordinates of a `Polygon Z`) is not checked: it needs WKT coordinate parsing,
which is delegated.
-/
namespace Owl2Verify.SemWeb.Full.GeoSparql

def crsPrefix : String := "<http://www.opengis.net/def/crs/OGC/1.3/CRS84>\n                 "

/-- The literals of C.2.1 carry the explicit CRS84 IRI.  By Req 15 a WKT literal without IRI has the
same SRS, so the graph uses the geometry data alone (`wkt`); `verbatim_literals` checks that each
printed literal splits into the CRS84 IRI and this geometry data.  (Long string literals with a
common prefix make `decide` too costly.) -/
def wkt (s : String) : GeomLit := ⟨.wkt, s⟩

def litA : GeomLit := wkt "Polygon((-83.6 34.1, -83.2 34.1, -83.2 34.5, -83.6 34.5, -83.6 34.1))"
def litAp : GeomLit := wkt "Point(-83.4 34.3)"
def litB : GeomLit := wkt "Polygon((-83.6 34.1, -83.4 34.1, -83.4 34.3, -83.6 34.3, -83.6 34.1))"
def litBp : GeomLit := wkt "Point(-83.5 34.2)"
def litC : GeomLit := wkt "Polygon((-83.2 34.3, -83.0 34.3, -83.0 34.5, -83.2 34.5, -83.2 34.3))"
def litCp : GeomLit := wkt "Point(-83.1 34.4)"
def litD : GeomLit := wkt "Polygon((-83.3 34.0, -83.1 34.0, -83.1 34.2, -83.3 34.2, -83.3 34.0))"
def litDp : GeomLit := wkt "Point(-83.2 34.1)"
def litE : GeomLit := wkt "LineString(-83.4 34.0, -83.3 34.3)"
def litF : GeomLit := wkt "Point(-83.4 34.4)"
/-- C.2.2.2 transient bounding box. -/
def litBox : GeomLit := wkt "Polygon ((-83.4 34.0, -83.1 34.0, -83.1 34.2, -83.4 34.2, -83.4 34.0))"
/-- The value of `geof:union(A, D)` (an L-shaped polygon), as the oracle returns it. -/
def litU : GeomLit := wkt "Polygon((-83.6 34.1, -83.3 34.1, -83.3 34.0, -83.1 34.0, -83.1 34.2, -83.2 34.2, -83.2 34.5, -83.6 34.5, -83.6 34.1))"

theorem verbatim_literals :
    [litAp, litBp, litCp, litDp, litE, litF].all (fun l =>
      parseWkt (crsPrefix ++ l.lex) == ⟨some crs84, l.lex⟩ && wktSrs l.lex == crs84) := by decide +kernel

theorem verbatim_literal_A :
    parseWkt (crsPrefix ++ "Polygon((-83.6 34.1, -83.2 34.1, -83.2 34.5,\n                 -83.6 34.5, -83.6 34.1))") =
      ⟨some crs84, "Polygon((-83.6 34.1, -83.2 34.1, -83.2 34.5,\n                 -83.6 34.5, -83.6 34.1))"⟩ := by
  decide +kernel

/-! ## C.2.1 Example data as a graph -/

def my (s : String) : RTerm := .iri ("my:" ++ s)

def exGraph : Graph :=
  [ (my "PlaceOfInterest", rdfType, I "rdfs:Class"),
    (my "PlaceOfInterest", subClassOfP, I "geo:Feature"),
    (my "A", rdfType, my "PlaceOfInterest"), (my "A", my "hasExactGeometry", my "AExactGeom"),
    (my "A", my "hasPointGeometry", my "APointGeom"),
    (my "B", rdfType, my "PlaceOfInterest"), (my "B", my "hasExactGeometry", my "BExactGeom"),
    (my "B", my "hasPointGeometry", my "BPointGeom"),
    (my "C", rdfType, my "PlaceOfInterest"), (my "C", my "hasExactGeometry", my "CExactGeom"),
    (my "C", my "hasPointGeometry", my "CPointGeom"),
    (my "D", rdfType, my "PlaceOfInterest"), (my "D", my "hasExactGeometry", my "DExactGeom"),
    (my "D", my "hasPointGeometry", my "DPointGeom"),
    (my "E", rdfType, my "PlaceOfInterest"), (my "E", my "hasExactGeometry", my "EExactGeom"),
    (my "F", rdfType, my "PlaceOfInterest"), (my "F", my "hasExactGeometry", my "FExactGeom"),
    (my "hasExactGeometry", rdfType, I "rdf:Property"),
    (my "hasExactGeometry", subPropertyOfP, I "geo:hasDefaultGeometry"),
    (my "hasExactGeometry", subPropertyOfP, I "geo:hasGeometry"),
    (my "hasPointGeometry", rdfType, I "rdf:Property"),
    (my "hasPointGeometry", subPropertyOfP, I "geo:hasGeometry"),
    (my "AExactGeom", rdfType, I "sf:Polygon"), (my "AExactGeom", I "geo:asWKT", .glit litA),
    (my "APointGeom", rdfType, I "sf:Point"), (my "APointGeom", I "geo:asWKT", .glit litAp),
    (my "BExactGeom", rdfType, I "sf:Polygon"), (my "BExactGeom", I "geo:asWKT", .glit litB),
    (my "BPointGeom", rdfType, I "sf:Point"), (my "BPointGeom", I "geo:asWKT", .glit litBp),
    (my "CExactGeom", rdfType, I "sf:Polygon"), (my "CExactGeom", I "geo:asWKT", .glit litC),
    (my "CPointGeom", rdfType, I "sf:Point"), (my "CPointGeom", I "geo:asWKT", .glit litCp),
    (my "DExactGeom", rdfType, I "sf:Polygon"), (my "DExactGeom", I "geo:asWKT", .glit litD),
    (my "DPointGeom", rdfType, I "sf:Point"), (my "DPointGeom", I "geo:asWKT", .glit litDp),
    (my "EExactGeom", rdfType, I "sf:LineString"), (my "EExactGeom", I "geo:asWKT", .glit litE),
    (my "FExactGeom", rdfType, I "sf:Point"), (my "FExactGeom", I "geo:asWKT", .glit litF) ]

/-! ## The oracle for the examples -/

def E' : Dim := .empty

/-- DE-9IM matrices worked out from the coordinates (first argument listed first). -/
def exMatrices : List ((GeomLit × GeomLit) × Mat) :=
  [ -- against A = [-83.6,-83.2] x [34.1,34.5]
    ((litA, litA), ⟨.d2, E', E', E', .d1, E', E', E', .d2⟩),
    ((litAp, litA), ⟨.d0, E', E', E', E', E', .d2, .d1, .d2⟩),
    ((litB, litA), ⟨.d2, E', E', .d1, .d1, E', .d2, .d1, .d2⟩),
    ((litBp, litA), ⟨.d0, E', E', E', E', E', .d2, .d1, .d2⟩),
    ((litC, litA), ⟨E', E', .d2, E', .d1, .d1, .d2, .d1, .d2⟩),
    ((litCp, litA), ⟨E', E', .d0, E', E', E', .d2, .d1, .d2⟩),
    ((litD, litA), ⟨.d2, .d1, .d2, .d1, .d0, .d1, .d2, .d1, .d2⟩),
    ((litDp, litA), ⟨E', .d0, E', E', E', E', .d2, .d1, .d2⟩),
    ((litE, litA), ⟨.d1, .d0, .d1, .d0, E', .d0, .d2, .d1, .d2⟩),
    ((litF, litA), ⟨.d0, E', E', E', E', E', .d2, .d1, .d2⟩),
    -- points against the box [-83.4,-83.1] x [34.0,34.2]
    ((litAp, litBox), ⟨E', E', .d0, E', E', E', .d2, .d1, .d2⟩),
    ((litBp, litBox), ⟨E', E', .d0, E', E', E', .d2, .d1, .d2⟩),
    ((litCp, litBox), ⟨E', E', .d0, E', E', E', .d2, .d1, .d2⟩),
    ((litDp, litBox), ⟨.d0, E', E', E', E', E', .d2, .d1, .d2⟩),
    -- exact geometries against U = A ∪ D
    ((litA, litU), ⟨.d2, E', E', .d1, .d1, E', .d2, .d1, .d2⟩),
    ((litB, litU), ⟨.d2, E', E', .d1, .d1, E', .d2, .d1, .d2⟩),
    ((litC, litU), ⟨E', E', .d2, E', .d1, .d1, .d2, .d1, .d2⟩),
    ((litD, litU), ⟨.d2, E', E', .d1, .d1, E', .d2, .d1, .d2⟩),
    ((litE, litU), ⟨.d1, .d0, .d1, .d0, E', .d0, .d2, .d1, .d2⟩),
    ((litF, litU), ⟨.d0, E', E', E', E', E', .d2, .d1, .d2⟩) ]

/-- Look a pair up, using the transpose for the reversed pair. -/
def exRelate (a b : GeomLit) : Option Mat :=
  match exMatrices.find? (·.1 == (a, b)) with
  | some (_, m) => some m
  | none => (exMatrices.find? (·.1 == (b, a))).map (·.2.transpose)

def exGType (l : GeomLit) : Option GType :=
  if [litA, litB, litC, litD, litBox, litU].contains l then some .A
  else if l == litE then some .L
  else if [litAp, litBp, litCp, litDp, litF].contains l then some .P else none

/-- Distances from C in metres (geodesic, rounded), for C.2.2.4. -/
def exDistC : List (GeomLit × Nat) :=
  [(litA, 0), (litB, 18390), (litD, 11132), (litE, 9193), (litF, 18379)]

def exOracle : GeometryOracle Nat where
  relate := exRelate
  gtype := exGType
  call
    | "union", [.geom a, .geom b] => if a == litA && b == litD then some (.geom litU) else none
    | "distance", [.geom c, .geom f, .uri _] =>
      if c == litC then (exDistC.find? (·.1 == f)).map (fun p => .dbl p.2) else none
    | _, _ => none
  agg _ _ _ := none

/-- The oracle's matrices satisfy the transpose law on the listed pairs by construction. -/
theorem exRelate_transpose : exMatrices.all fun ((a, b), m) =>
    exRelate a b == some m && exRelate b a == some m.transpose := by decide +kernel

/-! ## C.2.2 Example queries -/

/-- Pairs `(?f, ?fWKT)` for `?f my:p ?fGeom . ?fGeom geo:asWKT ?fWKT`. -/
def featureLits (p : String) : List (RTerm × RTerm × GeomLit) :=
  exGraph.filterMap fun (f, q, g) =>
    if q == my p then
      (exGraph.find? fun (g', r, _) => g' == g && r == I "geo:asWKT").bind fun
        | (_, _, .glit l) => some (f, g, l)
        | _ => none
    else none

def call2 (name : String) (a b : GeomLit) : Option Bool :=
  match evalCall exOracle .allRows name [.geom a, .geom b] with
  | some (.bool r) => some r
  | _ => none

/-- C.2.2.1 "Find all features that feature my:A contains": result my:B, my:F. -/
theorem query_C221 :
    ((featureLits "hasExactGeometry").filter fun (_, g, l) =>
        call2 "sfContains" litA l == some true && g != my "AExactGeom").map (·.1) =
      [my "B", my "F"] := by decide +kernel

/-- C.2.2.2 "Find all features that are within a transient bounding box geometry": result my:D. -/
theorem query_C222 :
    ((featureLits "hasPointGeometry").filter fun (_, _, l) => call2 "sfWithin" l litBox == some true).map
      (·.1) = [my "D"] := by decide +kernel

/-- C.2.2.3 "Find all features that touch the union of feature my:A and feature my:D": result my:C. -/
theorem query_C223 :
    ((featureLits "hasExactGeometry").filter fun (_, _, l) =>
        match evalCall exOracle .allRows "union" [.geom litA, .geom litD] with
        | some (.geom u) => call2 "sfTouches" l u == some true
        | _ => false).map (·.1) = [my "C"] := by decide +kernel

/-- Insertion of `(key, x)` into a list sorted by key. -/
def insertByKey {α : Type} (k : Nat) (x : α) : List (Nat × α) → List (Nat × α)
  | [] => [(k, x)]
  | (k', y) :: rest => if k ≤ k' then (k, x) :: (k', y) :: rest else (k', y) :: insertByKey k x rest

def sortByKey {α : Type} (l : List (Nat × α)) : List (Nat × α) := l.foldr (fun (k, x) acc => insertByKey k x acc) []

/-- C.2.2.4 "Find the 3 closest features to feature my:C": result my:A, my:D, my:E (compared as a
set: with geodesic metres E is nearer than D, with planar degrees they tie; Observation 26). -/
theorem query_C224 :
    let answers := ((featureLits "hasExactGeometry").filterMap fun (f, g, l) =>
      if g == my "CExactGeom" then none else
      match evalCall exOracle .allRows "distance" [.geom litC, .geom l, .uri "http://www.opengis.net/def/uom/OGC/1.0/metre"] with
      | some (.dbl d) => some (d, f)
      | _ => none)
    let top3 := ((sortByKey answers).take 3).map (·.2)
    top3.length = 3 ∧ [my "A", my "D", my "E"].all top3.contains := by decide +kernel

/-! ## C.2.3.1 Rule application: `geor:sfOverlaps` -/

/-- The data under RDFS entailment (Req 47): `my:hasExactGeometry rdfs:subPropertyOf
geo:hasDefaultGeometry` yields the default-geometry triples the rule needs. -/
def exClosed : Graph := rdfsClosure 1 exGraph

theorem closure_has_default_geometry :
    exClosed.contains (my "D", hasDefaultGeometryP, my "DExactGeom") ∧
    !exGraph.contains (my "D", hasDefaultGeometryP, my "DExactGeom") := by decide +kernel

def overlapsFn (rd : Reading) : GeomLit → GeomLit → Option Bool := topoExternal exOracle rd "geof:sfOverlaps"

/-- "Find all features or geometries that overlap feature my:A": the transformed query (asserted
triple, then the four branches) over the RDFS-closed data. -/
def answersC231 (rd : Reading) : List RTerm :=
  (subjects exClosed).filter fun f =>
    transformedHolds exClosed ["geo:asWKT"] "geo:sfOverlaps" (overlapsFn rd) f (my "A")

/-- Result printed in C.2.3.1: my:D, my:DExactGeom, my:E, my:EExactGeom — obtained with the
all-rows reading of "Applies To". -/
theorem query_C231_allRows :
    answersC231 .allRows = [my "D", my "E", my "DExactGeom", my "EExactGeom"] := by decide +kernel

/-- With the typed reading (overlaps only for A/A, P/P, L/L), the line E and its geometry are not
answers: the printed result presupposes that "Applies To" does not restrict (Observation 9). -/
theorem query_C231_typed :
    answersC231 .typed = [my "D", my "DExactGeom"] := by decide +kernel

/-- Without RDFS entailment there are no default geometries, and only the geometry-geometry branch
can fire (my:A has no `geo:asWKT`): no answers. -/
theorem query_C231_without_rdfs :
    ((subjects exGraph).filter fun f =>
      transformedHolds exGraph ["geo:asWKT"] "geo:sfOverlaps" (overlapsFn .allRows) f (my "A")) = [] := by
  decide +kernel

/-- The rule `geor:sfIntersects` with the 1.1 Table 6 function (the touches pattern) does not derive
`my:D geo:sfIntersects my:A`, although D's polygon overlaps A's; with the 1.0 function pattern it
does (Observation 8). -/
theorem intersects_rule_defect :
    ruleHolds exClosed ["geo:asWKT"] (topoExternal exOracle .allRows "geof:sfIntersects")
      (my "D") (my "A") = false ∧
    ruleHolds exClosed ["geo:asWKT"]
      (fun a b => (exRelate a b).map rowsIntersects.matches) (my "D") (my "A") = true := by
  decide +kernel

/-! ## 8.4.2 Two default geometries -/

def lit1 : GeomLit := wkt "Polygon((0 0, 1 0, 1 1, 0 1, 0 0))"
def lit2 : GeomLit := wkt "Polygon((5 5, 6 5, 6 6, 5 6, 5 5))"

def dcMat : Mat := ⟨E', E', .d2, E', E', .d1, .d2, .d1, .d2⟩
def selfMat : Mat := ⟨.d2, E', E', E', .d1, E', E', E', .d2⟩

def twoDefaults : Graph :=
  [ (my "f1", hasDefaultGeometryP, my "g1"), (my "f1", hasDefaultGeometryP, my "g2"),
    (my "g1", I "geo:asWKT", .glit lit1), (my "g2", I "geo:asWKT", .glit lit2) ]

def twoOracle : GeometryOracle Nat where
  relate a b := if a == b then some selfMat else some dcMat
  gtype _ := some .A
  call _ _ := none
  agg _ _ _ := none

/-- 8.4.2: "if a Feature my:f1 has two asserted default geometries, and those two geometries are
disjoint polygons, the query below could return a non-zero count on a system supporting the
GeoSPARQL Query Rewrite Extension (rule geor:sfDisjoint)" — `{ :f1 geo:sfDisjoint :f1 }` holds. -/
theorem two_default_geometries_self_disjoint :
    transformedHolds twoDefaults ["geo:asWKT"] "geo:sfDisjoint"
      (topoExternal twoOracle .allRows "geof:sfDisjoint") (my "f1") (my "f1") = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.GeoSparql
