import Owl2Verify.SemWeb.Full.GeoSparql.Basic
/-!
# OGC GeoSPARQL 1.1: the three topological relation families and their DE-9IM tables

Sections 9.1 to 9.5 (Tables 2, 3, 4, 5: the properties of the Topology Vocabulary Extension) and
11.3 to 11.5 (Tables 6, 7, 8: the query functions of the Geometry Topology Extension).

Every table cell is transcribed as the string printed in the HTML edition of 22-047r1 and parsed by
`parseCell`; nothing is corrected.  Where a cell carries a geometry-type qualifier ("for P/L, P/A,
L/A; ... for L/L") the cell is split into (qualifier, string) pairs, which is the only structuring
added.  The GeoSPARQL 1.0 tables (OGC 11-052r4, Tables 2 and 5) are transcribed for comparison where
they differ.

Two readings of the "Applies To Geometry Types" column are given, because the document does not say
what a relation means outside it (Observation 9):
* `allRows`: the column is informative; the relation holds when any row of any cell matches;
* `typed`: rows are selected by the qualifier of the actual geometry types, and the relation is false
  for type pairs outside "Applies To".

The consistency checks between the families are at the end: Table 2 against Table 6, Table 3
against Table 7, Table 4 against Table 8, the ontology file's `skos:definition` strings and
`owl:equivalentProperty` axioms, transposition (converse) pairs, and Table 5 on the DE-9IM matrices
of closed non-empty regions.
-/
namespace Owl2Verify.SemWeb.Full.GeoSparql

/-- "The symbol P is used for 0-dimensional geometries (e.g. points). The symbol L is used for
1-dimensional geometries (e.g. lines), and the symbol A is used for 2-dimensional geometries". -/
inductive GType where
  | P | L | A
  deriving DecidableEq, Repr

def GType.all : List GType := [.P, .L, .A]

/-- "the notation X/Y is used to denote applying a spatial relation to geometry types X and Y" -/
abbrev TPair := GType × GType

def allPairs : List TPair := GType.all.flatMap fun x => GType.all.map fun y => (x, y)

/-- The "Applies To Geometry Types" column. -/
inductive Applies where
  | all
  | allExceptPP
  | only (ps : List TPair)
  deriving DecidableEq, Repr

def Applies.contains : Applies → TPair → Bool
  | .all, _ => true
  | .allExceptPP, p => p != (.P, .P)
  | .only ps, p => ps.contains p

/-- 9.1 "relation_family: Specifies the set of topological spatial relations to support." -/
inductive Family where
  | sf | eh | rcc8
  deriving DecidableEq, Repr

/-- One row of Tables 2-4.  `cells`: (qualifier, verbatim pattern string); an empty qualifier list
means the cell is unqualified. -/
structure RelRow where
  name : String
  iri : String
  domainRange : String
  applies : Applies
  cells : List (List TPair × String)
  deriving Repr, DecidableEq

/-- One row of Tables 6-8: function IRI and the pattern cells. -/
structure FunRow where
  iri : String
  cells : List (List TPair × String)
  deriving Repr, DecidableEq

/-- Parse all cells and OR them ("allRows" reading). -/
def cellsPattern (cs : List (List TPair × String)) : Option Pattern :=
  (cs.mapM fun c => parseCell c.2).map List.flatten

/-- Cells relevant to a type pair ("typed" reading): unqualified cells, or cells whose qualifier
names the pair. -/
def cellsPatternFor (cs : List (List TPair × String)) (p : TPair) : Option Pattern :=
  cellsPattern (cs.filter fun c => c.1.isEmpty || c.1.contains p)

/-! ## 9.2 Table 2 — Simple Features Topological Relations -/

def AA : TPair := (.A, .A)
def PP : TPair := (.P, .P)
def LL : TPair := (.L, .L)
def PL : TPair := (.P, .L)
def PA : TPair := (.P, .A)
def LA : TPair := (.L, .A)
def AL : TPair := (.A, .L)

/-- Table 2, verbatim (HTML edition).  Note the disjoint cell `(FF**FF****)` has ten characters. -/
def table2 : List RelRow :=
  [ ⟨"equals", "sfEquals", "geo:SpatialObject", .all, [([], "(TFFFTFFFT)")]⟩,
    ⟨"disjoint", "sfDisjoint", "geo:SpatialObject", .all, [([], "(FF**FF****)")]⟩,
    ⟨"intersects", "sfIntersects", "geo:SpatialObject", .all,
      [([], "(T******** *T******* ***T***** ****T****)")]⟩,
    ⟨"touches", "sfTouches", "geo:SpatialObject", .allExceptPP,
      [([], "(FT******* F**T***** F***T****)")]⟩,
    ⟨"within", "sfWithin", "geo:SpatialObject", .all, [([], "(T*F**F***)")]⟩,
    ⟨"contains", "sfContains", "geo:SpatialObject", .all, [([], "(T*****FF*)")]⟩,
    ⟨"overlaps", "sfOverlaps", "geo:SpatialObject", .only [AA, PP, LL],
      [([AA, PP], "(T*T***T**)"), ([LL], "(1*T***T**)")]⟩,
    ⟨"crosses", "sfCrosses", "geo:SpatialObject", .only [PL, PA, LA, LL],
      [([PL, PA, LA], "(T*T***T**)"), ([LL], "(0********)")]⟩ ]

/-! ## 9.3 Table 3 — Egenhofer Topological Relations -/

def table3 : List RelRow :=
  [ ⟨"equals", "ehEquals", "geo:SpatialObject", .all, [([], "(TFFFTFFFT)")]⟩,
    ⟨"disjoint", "ehDisjoint", "geo:SpatialObject", .all, [([], "(FF*FF****)")]⟩,
    ⟨"meet", "ehMeet", "geo:SpatialObject", .allExceptPP, [([], "(FT******* F**T***** F***T****)")]⟩,
    ⟨"overlap", "ehOverlap", "geo:SpatialObject", .all, [([], "(T*T***T**)")]⟩,
    ⟨"covers", "ehCovers", "geo:SpatialObject", .only [AA, AL, LL], [([], "(T*TFT*FF*)")]⟩,
    ⟨"covered by", "ehCoveredBy", "geo:SpatialObject", .only [AA, LA, LL], [([], "(TFF*TFT**)")]⟩,
    ⟨"inside", "ehInside", "geo:SpatialObject", .all, [([], "(TFF*FFT**)")]⟩,
    ⟨"contains", "ehContains", "geo:SpatialObject", .all, [([], "(T*TFF*FF*)")]⟩ ]

/-! ## 9.4 Table 4 — RCC8 Topological Relations -/

def table4 : List RelRow :=
  [ ⟨"equals", "rcc8eq", "geo:SpatialObject", .only [AA], [([], "(TFFFTFFFT)")]⟩,
    ⟨"disconnected", "rcc8dc", "geo:SpatialObject", .only [AA], [([], "(FFTFFTTTT)")]⟩,
    ⟨"externally connected", "rcc8ec", "geo:SpatialObject", .only [AA], [([], "(FFTFTTTTT)")]⟩,
    ⟨"partially overlapping", "rcc8po", "geo:SpatialObject", .only [AA], [([], "(TTTTTTTTT)")]⟩,
    ⟨"tangential proper part inverse", "rcc8tppi", "geo:SpatialObject", .only [AA],
      [([], "(TTTFTTFFT)")]⟩,
    ⟨"tangential proper part", "rcc8tpp", "geo:SpatialObject", .only [AA], [([], "(TFFTTFTTT)")]⟩,
    ⟨"non-tangential proper part", "rcc8ntpp", "geo:SpatialObject", .only [AA],
      [([], "(TFFTFFTTT)")]⟩,
    ⟨"non-tangential proper part inverse", "rcc8ntppi", "geo:SpatialObject", .only [AA],
      [([], "(TTTFFTFFT)")]⟩ ]

/-- Req 8, 9, 10: the property lists of the requirements, verbatim order. -/
def req8Props : List String :=
  ["sfEquals", "sfDisjoint", "sfIntersects", "sfTouches", "sfCrosses", "sfWithin", "sfContains",
   "sfOverlaps"]
def req9Props : List String :=
  ["ehEquals", "ehDisjoint", "ehMeet", "ehOverlap", "ehCovers", "ehCoveredBy", "ehInside",
   "ehContains"]
def req10Props : List String :=
  ["rcc8eq", "rcc8dc", "rcc8ec", "rcc8po", "rcc8tppi", "rcc8tpp", "rcc8ntpp", "rcc8ntppi"]

def tableOf : Family → List RelRow
  | .sf => table2 | .eh => table3 | .rcc8 => table4

def reqPropsOf : Family → List String
  | .sf => req8Props | .eh => req9Props | .rcc8 => req10Props

/-- Each requirement lists exactly the relations of its table (as sets). -/
theorem req_props_match_tables :
    ∀ f ∈ [Family.sf, .eh, .rcc8],
      (reqPropsOf f).all (fun p => (tableOf f).any (·.iri == p)) ∧
      (tableOf f).all (fun r => (reqPropsOf f).contains r.iri) ∧
      (tableOf f).length = 8 := by decide

/-! ## 11.3-11.5 Tables 6, 7, 8 — query functions -/

/-- Table 6 (Simple Features query functions), verbatim.  Note the intersects cell repeats the
touches cell, and crosses L/L is `(0*T***T**)` here but `(0********)` in Table 2. -/
def table6 : List FunRow :=
  [ ⟨"sfEquals", [([], "(TFFFTFFFT)")]⟩,
    ⟨"sfDisjoint", [([], "(FF*FF****)")]⟩,
    ⟨"sfIntersects", [([], "(FT******* F**T***** F***T****)")]⟩,
    ⟨"sfTouches", [([], "(FT******* F**T***** F***T****)")]⟩,
    ⟨"sfCrosses", [([PL, PA, LA], "(T*T***T**)"), ([LL], "(0*T***T**)")]⟩,
    ⟨"sfWithin", [([], "(T*F**F***)")]⟩,
    ⟨"sfContains", [([], "(T*****FF*)")]⟩,
    ⟨"sfOverlaps", [([AA, PP], "(T*T***T**)"), ([LL], "(1*T***T**)")]⟩ ]

def table7 : List FunRow :=
  [ ⟨"ehEquals", [([], "(TFFFTFFFT)")]⟩,
    ⟨"ehDisjoint", [([], "(FF*FF****)")]⟩,
    ⟨"ehMeet", [([], "(FT******* F**T***** F***T****)")]⟩,
    ⟨"ehOverlap", [([], "(T*T***T**)")]⟩,
    ⟨"ehCovers", [([], "(T*TFT*FF*)")]⟩,
    ⟨"ehCoveredBy", [([], "(TFF*TFT**)")]⟩,
    ⟨"ehInside", [([], "(TFF*FFT**)")]⟩,
    ⟨"ehContains", [([], "(T*TFF*FF*)")]⟩ ]

def table8 : List FunRow :=
  [ ⟨"rcc8eq", [([], "(TFFFTFFFT)")]⟩,
    ⟨"rcc8dc", [([], "(FFTFFTTTT)")]⟩,
    ⟨"rcc8ec", [([], "(FFTFTTTTT)")]⟩,
    ⟨"rcc8po", [([], "(TTTTTTTTT)")]⟩,
    ⟨"rcc8tppi", [([], "(TTTFTTFFT)")]⟩,
    ⟨"rcc8tpp", [([], "(TFFTTFTTT)")]⟩,
    ⟨"rcc8ntpp", [([], "(TFFTFFTTT)")]⟩,
    ⟨"rcc8ntppi", [([], "(TTTFFTFFT)")]⟩ ]

def funTableOf : Family → List FunRow
  | .sf => table6 | .eh => table7 | .rcc8 => table8

/-- Req 44, 45, 46 list the same eight local names per family as Req 8, 9, 10 (as `geof:` IRIs). -/
theorem fun_tables_names : ∀ f ∈ [Family.sf, .eh, .rcc8],
    ((funTableOf f).all fun r => (reqPropsOf f).contains r.iri) ∧
    ((reqPropsOf f).all fun p => (funTableOf f).any (·.iri == p)) := by decide

/-! ## GeoSPARQL 1.0 (OGC 11-052r4) tables, for comparison -/

/-- 1.0 Table 2 (Simple Features relations): identical to 1.1 Table 2 except the disjoint cell,
which is `(FF*FF****)` in 1.0. -/
def table2v10 : List RelRow :=
  table2.map fun r => if r.iri == "sfDisjoint" then { r with cells := [([], "(FF*FF****)")] } else r

/-- 1.0 Table 5 (Simple Features query functions): identical to 1.1 Table 6 except the intersects
cell, which in 1.0 is `(T******** *T******* ***T***** ****T****)`.  The crosses L/L cell
`(0*T***T**)` is already in 1.0. -/
def table6v10 : List FunRow :=
  table6.map fun r => if r.iri == "sfIntersects"
    then { r with cells := [([], "(T******** *T******* ***T***** ****T****)")] } else r

/-! ## Evaluation of a relation on a DE-9IM matrix -/

/-- "allRows" reading. -/
def RelRow.holdsAll (r : RelRow) (m : Mat) : Option Bool := (cellsPattern r.cells).map (·.matches m)

/-- "typed" reading: false outside "Applies To", otherwise the rows for the actual pair. -/
def RelRow.holdsTyped (r : RelRow) (p : TPair) (m : Mat) : Option Bool :=
  if r.applies.contains p then (cellsPatternFor r.cells p).map (·.matches m) else some false

def FunRow.holdsAll (r : FunRow) (m : Mat) : Option Bool := (cellsPattern r.cells).map (·.matches m)

def FunRow.holdsTypedWith (r : FunRow) (ap : Applies) (p : TPair) (m : Mat) : Option Bool :=
  if ap.contains p then (cellsPatternFor r.cells p).map (·.matches m) else some false

def findRel (t : List RelRow) (iri : String) : Option RelRow := t.find? (·.iri == iri)
def findFun (t : List FunRow) (iri : String) : Option FunRow := t.find? (·.iri == iri)

/-! ## Consistency checks between the tables -/

/-- Which rows of Table 2 do not parse as DE-9IM patterns: only disjoint (ten characters). -/
theorem table2_unparsable :
    (table2.filter fun r => (cellsPattern r.cells).isNone).map (·.iri) = ["sfDisjoint"] := by
  decide

theorem tables_3_to_8_parse :
    table3.all (fun r => (cellsPattern r.cells).isSome) ∧
    table4.all (fun r => (cellsPattern r.cells).isSome) ∧
    table6.all (fun r => (cellsPattern r.cells).isSome) ∧
    table7.all (fun r => (cellsPattern r.cells).isSome) ∧
    table8.all (fun r => (cellsPattern r.cells).isSome) ∧
    table2v10.all (fun r => (cellsPattern r.cells).isSome) := by decide

/-- Rows whose property table cells and function table cells differ (as parsed patterns, with the
same qualifiers). -/
def tableDiff (ps : List RelRow) (fs : List FunRow) : List String :=
  ps.filterMap fun r =>
    match findFun fs r.iri with
    | none => some r.iri
    | some f =>
      if (r.cells.map (·.1) == f.cells.map (·.1)) &&
         (match cellsPattern r.cells, cellsPattern f.cells with
          | some a, some b => a == b
          | _, _ => false)
      then none else some r.iri

/-- Table 2 against Table 6: disjoint (Table 2 unparsable), intersects (Table 6 has the touches
pattern), crosses (L/L row differs). -/
theorem table2_vs_table6 : tableDiff table2 table6 = ["sfDisjoint", "sfIntersects", "sfCrosses"] := by
  decide

theorem table3_vs_table7 : tableDiff table3 table7 = [] := by decide
theorem table4_vs_table8 : tableDiff table4 table8 = [] := by decide

/-- In GeoSPARQL 1.0 only the crosses L/L discrepancy was present. -/
theorem table2_vs_table6_v10 : tableDiff table2v10 table6v10 = ["sfCrosses"] := by decide

/-- The two 1.1 defects are new in 1.1: 1.1 Table 2 differs from 1.0 only at disjoint, and 1.1
Table 6 from 1.0 only at intersects. -/
theorem v11_changes :
    (table2.zip table2v10).filterMap (fun (a, b) => if a.cells == b.cells then none else some a.iri)
      = ["sfDisjoint"] ∧
    (table6.zip table6v10).filterMap (fun (a, b) => if a.cells == b.cells then none else some a.iri)
      = ["sfIntersects"] := by decide

/-! ### The explicit rows (for proofs over all matrices) -/

def rowEquals : Row := ⟨.T, .F, .F, .F, .T, .F, .F, .F, .T⟩
def rowDisjoint : Row := ⟨.F, .F, .any, .F, .F, .any, .any, .any, .any⟩
def rowsIntersects : Pattern :=
  [⟨.T, .any, .any, .any, .any, .any, .any, .any, .any⟩,
   ⟨.any, .T, .any, .any, .any, .any, .any, .any, .any⟩,
   ⟨.any, .any, .any, .T, .any, .any, .any, .any, .any⟩,
   ⟨.any, .any, .any, .any, .T, .any, .any, .any, .any⟩]
def rowsTouches : Pattern :=
  [⟨.F, .T, .any, .any, .any, .any, .any, .any, .any⟩,
   ⟨.F, .any, .any, .T, .any, .any, .any, .any, .any⟩,
   ⟨.F, .any, .any, .any, .T, .any, .any, .any, .any⟩]

theorem parse_disjoint_t6 : cellsPattern ((findFun table6 "sfDisjoint").map (·.cells) |>.getD []) =
    some [rowDisjoint] := by decide
theorem parse_intersects_t2 :
    cellsPattern ((findRel table2 "sfIntersects").map (·.cells) |>.getD []) = some rowsIntersects := by
  decide
theorem parse_intersects_t6 :
    cellsPattern ((findFun table6 "sfIntersects").map (·.cells) |>.getD []) = some rowsTouches := by
  decide

/-- With the Table 2 intersects pattern, intersects is exactly the negation of disjoint, for every
matrix (Table 5's "intersects = ¬ disjoint" and the ontology's definition "not spatially
disjoint"). -/
theorem intersects_iff_not_disjoint (m : Mat) :
    Pattern.matches rowsIntersects m = !rowDisjoint.matches m := by
  cases m with
  | mk ii ib ie bi bb be ei eb ee =>
    cases ii <;> cases ib <;> cases bi <;> cases bb <;>
      simp [Pattern.matches, Row.matches, rowsIntersects, rowDisjoint, PV.allows]

/-- The equals matrix of a 2-dimensional region with itself. -/
def eqRegionMat : Mat := ⟨.d2, .empty, .empty, .empty, .d1, .empty, .empty, .empty, .d2⟩

/-- With the Table 6 intersects pattern, a region does not "intersect" itself although it is not
disjoint from itself: Table 6 contradicts Table 2, Table 5 and the 11.3 text "consistent with
their corresponding DE-9IM intersection patterns, as defined by Simple Features". -/
theorem table6_intersects_wrong :
    (findFun table6 "sfIntersects").bind (·.holdsAll eqRegionMat) = some false ∧
    (findFun table6 "sfDisjoint").bind (·.holdsAll eqRegionMat) = some false ∧
    (findRel table2 "sfIntersects").bind (·.holdsAll eqRegionMat) = some true := by decide

/-- Under Table 6, `geof:sfIntersects` and `geof:sfTouches` are the same function. -/
theorem table6_intersects_is_touches :
    (findFun table6 "sfIntersects").map (·.cells) = (findFun table6 "sfTouches").map (·.cells) := by
  decide

/-- The matrix of a point with itself: the interiors meet in dimension 0; a point has an empty
boundary (Simple Features: "The boundary of a Point is the empty set"), so every cell involving a
boundary is empty. -/
def pointSelfMat : Mat := ⟨.d0, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .d2⟩

/-- `(TFFFTFFFT)` requires the boundaries to meet, so a point (or any geometry with empty boundary,
such as a closed line or a MultiPoint) is not `sfEquals`/`ehEquals` to itself, although Tables 2 and
3 say equals applies to "All" geometry types (Observation 10; the Simple Features pattern for
equals is `T*F**FFF*`). -/
theorem equals_fails_for_points :
    (findFun table6 "sfEquals").bind (·.holdsAll pointSelfMat) = some false ∧
    (findFun table7 "ehEquals").bind (·.holdsAll pointSelfMat) = some false ∧
    (findRel table2 "sfEquals").bind (·.holdsTyped PP pointSelfMat) = some false ∧
    (findFun table6 "sfWithin").bind (·.holdsAll pointSelfMat) = some true := by decide

/-- Every matrix with an empty boundary/boundary cell fails `(TFFFTFFFT)`. -/
theorem equals_needs_boundaries (m : Mat) (h : m.bb = .empty) : rowEquals.matches m = false := by
  cases m with
  | mk ii ib ie bi bb be ei eb ee =>
    simp only at h; subst h
    simp [Row.matches, rowEquals, PV.allows]

/-! ### Crosses for L/L: `(0********)` (Table 2) against `(0*T***T**)` (Table 6) -/

def rowCrossLL2 : Row := ⟨.p0, .any, .any, .any, .any, .any, .any, .any, .any⟩
def rowCrossLL6 : Row := ⟨.p0, .any, .T, .any, .any, .any, .T, .any, .any⟩

theorem parse_crosses_LL :
    cellsPatternFor ((findRel table2 "sfCrosses").map (·.cells) |>.getD []) LL = some [rowCrossLL2] ∧
    cellsPatternFor ((findFun table6 "sfCrosses").map (·.cells) |>.getD []) LL = some [rowCrossLL6] := by
  decide

/-- As patterns the two differ: a matrix with a 0-dimensional interior intersection and an empty
interior/exterior intersection matches one and not the other. -/
theorem crosses_LL_differ :
    rowCrossLL2.matches ⟨.d0, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .d2⟩ = true ∧
    rowCrossLL6.matches ⟨.d0, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .d2⟩ = false := by
  decide

/-- They agree on every matrix in which, whenever the interiors meet in dimension 0, the interior of
each line also meets the exterior of the other.  This holds for real line/line pairs (a curve whose
interior lies inside another curve meets its interior in dimension 1), which is a geometric fact
outside the document, stated here as the hypothesis `h`. -/
theorem crosses_LL_agree (m : Mat) (h : m.ii = .d0 → m.ie ≠ .empty ∧ m.ei ≠ .empty) :
    rowCrossLL2.matches m = rowCrossLL6.matches m := by
  cases m with
  | mk ii ib ie bi bb be ei eb ee =>
    simp only at h
    cases ii <;> cases ie <;> cases ei <;> simp_all [Row.matches, rowCrossLL2, rowCrossLL6, PV.allows]

/-! ### The ontology file `geo.ttl` (GeoSPARQL 1.1 release) -/

/-- `skos:definition` strings of the 24 relation properties, the part after "DE-9IM: ", verbatim. -/
def ttlDefPatterns : List (String × String) :=
  [ ("ehContains", "T*TFF*FF*"), ("ehCoveredBy", "TFF*TFT**"), ("ehCovers", "T*TFT*FF*"),
    ("ehDisjoint", "FF*FF****"), ("ehEquals", "TFFFTFFFT"), ("ehInside", "TFF*FFT**"),
    ("ehMeet", "FT******* ^ F**T***** ^ F***T****"), ("ehOverlap", "T*T***T**"),
    ("rcc8dc", "FFTFFTTTT"), ("rcc8ec", "FFTFTTTTT"), ("rcc8eq", "TFFFTFFFT"),
    ("rcc8ntpp", "TFFTFFTTT"), ("rcc8ntppi", "TTTFFTFFT"), ("rcc8po", "TTTTTTTTT"),
    ("rcc8tpp", "TFFTTFTTT"), ("rcc8tppi", "TTTFTTFFT"),
    ("sfContains", "T*****FF*"), ("sfCrosses", "T*T******"), ("sfDisjoint", "FF*FF****"),
    ("sfEquals", "TFFFTFFFT"), ("sfIntersects", "T******** ^ *T******* ^ ***T***** ^ ****T****"),
    ("sfOverlaps", "T*T***T**"), ("sfTouches", "FT******* ^ F**T***** ^ F***T****"),
    ("sfWithin", "T*F**F***") ]

/-- Read a `skos:definition` pattern, treating " ^ " as a row separator (the tables say the rows
are OR-ed; `^` is the usual sign for AND, Observation 12). -/
def parseTtlPattern (s : String) : Option Pattern :=
  let words := (splitSpaces s.toList [] []).filter (· != ['^'])
  words.mapM rowOfChars

/-- Relations whose ontology-file pattern differs from the (all-rows) pattern of the document's
property table. -/
def ttlDiff : List String :=
  ttlDefPatterns.filterMap fun (iri, s) =>
    let tab := (findRel table2 iri).orElse (fun _ => (findRel table3 iri).orElse fun _ => findRel table4 iri)
    match tab with
    | none => some iri
    | some r => if (parseTtlPattern s).isSome && parseTtlPattern s == cellsPattern r.cells then none
                else some iri

/-- The ontology agrees with Tables 3 and 4 everywhere; it disagrees with Table 2 on crosses
(`T*T******`, no L/L row), overlaps (no L/L row) and disjoint (where Table 2 is unparsable and the
ontology has the 1.0 pattern). -/
theorem ttl_vs_tables : ttlDiff = ["sfCrosses", "sfDisjoint", "sfOverlaps"] := by decide

/-- `owl:equivalentProperty` axioms between the families in `geo.ttl`. -/
def ttlEquivalent : List (String × String) :=
  [("ehDisjoint", "sfDisjoint"), ("ehEquals", "sfEquals"), ("ehMeet", "sfTouches"),
   ("sfDisjoint", "ehDisjoint"), ("sfEquals", "ehEquals"), ("sfTouches", "ehMeet")]

/-- The ontology's equivalences are justified by the function tables (identical patterns and the
same "Applies To"). -/
theorem ttl_equivalences_sound :
    ttlEquivalent.all fun (a, b) =>
      let fa := (findFun table6 a).orElse fun _ => findFun table7 a
      let fb := (findFun table6 b).orElse fun _ => findFun table7 b
      let ra := (findRel table2 a).orElse fun _ => findRel table3 a
      let rb := (findRel table2 b).orElse fun _ => findRel table3 b
      (fa.bind (fun x => cellsPattern x.cells)) == (fb.bind fun x => cellsPattern x.cells) &&
      (ra.map (·.applies)) == (rb.map (·.applies)) := by decide

/-! ### Converse pairs: the pattern of `b R a` is the transpose of that of `a R b` -/

def Pattern.transpose (p : Pattern) : Pattern := p.map Row.transpose

/-- Two OR-patterns with the same set of rows. -/
def samePatternSet (p q : Pattern) : Bool := p.all (q.contains ·) && q.all (p.contains ·)

def conversePairs : List (String × String) :=
  [("sfWithin", "sfContains"), ("ehInside", "ehContains"), ("ehCoveredBy", "ehCovers"),
   ("rcc8tpp", "rcc8tppi"), ("rcc8ntpp", "rcc8ntppi")]

def symmetricRels : List String :=
  ["sfEquals", "sfIntersects", "sfTouches", "sfOverlaps", "ehEquals", "ehDisjoint", "ehMeet",
   "ehOverlap", "rcc8eq", "rcc8dc", "rcc8ec", "rcc8po"]

def funPattern (iri : String) : Option Pattern :=
  ((findFun table6 iri).orElse fun _ => (findFun table7 iri).orElse fun _ => findFun table8 iri).bind
    fun r => cellsPattern r.cells

theorem converse_pairs_transpose :
    conversePairs.all fun (a, b) =>
      match funPattern a, funPattern b with
      | some p, some q => samePatternSet p.transpose q
      | _, _ => false := by decide

theorem symmetric_relations_transpose_invariant :
    symmetricRels.all fun a =>
      match funPattern a with
      | some p => samePatternSet p.transpose p
      | none => false := by decide

/-- Because `Row.matches_transpose`, a transposition-invariant pattern denotes a symmetric relation
for every oracle that satisfies the transpose law; see `Functions.lean`. -/
theorem Pattern.matches_transpose (p : Pattern) (m : Mat) :
    p.transpose.matches m.transpose = p.matches m := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [Pattern.transpose, List.map, Pattern.matches, List.any_cons] at *
    rw [Row.matches_transpose, ih]

/-! ## 9.5 Table 5 on closed non-empty regions -/

/-- The matrices of two closed, non-empty, simple regions: one per row of Table 4, with `T` read as
dimension 2 for interior/exterior pairs, 1 for interior/boundary pairs and the given dimension for
boundary/boundary (1, or 0 for regions touching at points).  This is the standard result
(Egenhofer and Franzosa 1991) that Table 4 itself records. -/
def regionMatOf (r : Row) (bbDim : Dim) : Mat :=
  let v (p : PV) (d : Dim) : Dim := if p == .F then .empty else d
  ⟨v r.ii .d2, v r.ib .d1, v r.ie .d2, v r.bi .d1, v r.bb bbDim, v r.be .d1, v r.ei .d2,
   v r.eb .d1, v r.ee .d2⟩

/-- All region matrices, named by the RCC8 relation, with both boundary dimensions where the
boundaries meet. -/
def regionMats : List (String × Mat) :=
  table4.flatMap fun r =>
    match cellsPattern r.cells with
    | some [row] =>
      if row.bb == .T && r.iri != "rcc8eq" then [(r.iri, regionMatOf row .d1), (r.iri ++ "/bb0", regionMatOf row .d0)]
      else [(r.iri, regionMatOf row .d1)]
    | _ => []

theorem regionMats_count : regionMats.length = 12 := by decide

/-- Every region matrix matches exactly one RCC8 pattern (jointly exhaustive, pairwise disjoint on
regions), and exactly one Egenhofer relation of Table 3. -/
theorem rcc8_jepd_on_regions :
    regionMats.all (fun (_, m) => (table4.filter fun r => r.holdsAll m == some true).length == 1) ∧
    regionMats.all (fun (_, m) => (table3.filter fun r => r.holdsAll m == some true).length == 1) := by
  decide

/-- A Table 5 entry: a single relation, a negated relation, or an OR of relations. -/
inductive Combo where
  | rel (iri : String)
  | neg (iri : String)
  | anyOf (iris : List String)
  deriving Repr

/-- Table 5 — Equivalent Simple Features, RCC8 and Egenhofer relations (verbatim names mapped to
IRIs). -/
def table5 : List (String × Combo × Combo) :=
  [ ("sfEquals", .rel "rcc8eq", .rel "ehEquals"),
    ("sfDisjoint", .rel "rcc8dc", .rel "ehDisjoint"),
    ("sfIntersects", .neg "rcc8dc", .neg "ehDisjoint"),
    ("sfTouches", .rel "rcc8ec", .rel "ehMeet"),
    ("sfWithin", .anyOf ["rcc8ntpp", "rcc8tpp"], .anyOf ["ehInside", "ehCoveredBy"]),
    ("sfContains", .anyOf ["rcc8ntppi", "rcc8tppi"], .anyOf ["ehContains", "ehCovers"]),
    ("sfOverlaps", .rel "rcc8po", .rel "ehOverlap") ]

/-- Evaluate a relation by IRI with the A/A ("typed") reading of a given SF table and Tables 3, 4. -/
def evalRelAA (sfTab : List RelRow) (iri : String) (m : Mat) : Option Bool :=
  ((findRel sfTab iri).orElse fun _ => (findRel table3 iri).orElse fun _ => findRel table4 iri).bind
    fun r => r.holdsTyped AA m

def Combo.eval (sfTab : List RelRow) (m : Mat) : Combo → Option Bool
  | .rel i => evalRelAA sfTab i m
  | .neg i => (evalRelAA sfTab i m).map (!·)
  | .anyOf is => (is.mapM fun i => evalRelAA sfTab i m).map (·.any id)

/-- For each Table 5 row, the region matrices on which the three columns do not agree (or are
undefined). -/
def table5Failures (sfTab : List RelRow) : List (String × List String) :=
  table5.filterMap fun (sf, rcc, eh) =>
    let bad := regionMats.filterMap fun (n, m) =>
      let a := evalRelAA sfTab sf m
      let b := rcc.eval sfTab m
      let c := eh.eval sfTab m
      if a.isSome && a == b && b == c then none else some n
    if bad.isEmpty then none else some (sf, bad)

/-- The Simple Features table built from the function patterns of Table 6 (same "Applies To" as
Table 2). -/
def table2FromFunctions : List RelRow :=
  table2.map fun r => match findFun table6 r.iri with
    | some f => { r with cells := f.cells }
    | none => r

/-- Table 5 checked on all closed non-empty region pairs, with the property patterns of Table 2:
disjoint cannot be evaluated (Table 2's cell does not parse), and `within`/`contains` fail on equal
regions (Simple Features within/contains include equality; RCC8 proper parts and Egenhofer
inside/coveredBy/contains/covers do not).  The RCC8 and Egenhofer columns agree with each other
everywhere (`table5_rcc8_vs_eh`). -/
theorem table5_with_table2 :
    table5Failures table2 =
      [("sfDisjoint", ["rcc8eq", "rcc8dc", "rcc8ec", "rcc8ec/bb0", "rcc8po", "rcc8po/bb0",
          "rcc8tppi", "rcc8tppi/bb0", "rcc8tpp", "rcc8tpp/bb0", "rcc8ntpp", "rcc8ntppi"]),
       ("sfWithin", ["rcc8eq"]), ("sfContains", ["rcc8eq"])] := by decide

/-- With the 1.0 property table: only within/contains on equal regions. -/
theorem table5_with_table2v10 :
    table5Failures table2v10 = [("sfWithin", ["rcc8eq"]), ("sfContains", ["rcc8eq"])] := by decide

/-- With the function patterns of Table 6: intersects also fails, on every pair that is not merely
touching. -/
theorem table5_with_table6 :
    table5Failures table2FromFunctions =
      [("sfIntersects", ["rcc8eq", "rcc8po", "rcc8po/bb0", "rcc8tppi", "rcc8tppi/bb0", "rcc8tpp",
          "rcc8tpp/bb0", "rcc8ntpp", "rcc8ntppi"]),
       ("sfWithin", ["rcc8eq"]), ("sfContains", ["rcc8eq"])] := by decide

/-- The RCC8 and Egenhofer columns of Table 5 agree on every region matrix. -/
theorem table5_rcc8_vs_eh :
    table5.all fun (_, rcc, eh) =>
      regionMats.all fun (_, m) => rcc.eval table2v10 m == eh.eval table2v10 m := by decide

end Owl2Verify.SemWeb.Full.GeoSparql
