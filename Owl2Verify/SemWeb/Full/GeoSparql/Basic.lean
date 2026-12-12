/-!
# OGC GeoSPARQL 1.1 (OGC 22-047r1): namespaces and the DE-9IM pattern language

Sections 6.2, 6.3, the preamble of Clause 9, the preamble of Clause 11 and 11.2 (`geof:relate`).

The Dimensionally Extended 9-Intersection Model (DE-9IM) is delegated by the document to Simple
Features (ISO 19125-1).  What the document itself states is the pattern alphabet:

  "Possible pattern values are -1 (empty), 0, 1, 2, T (true) = {0, 1, 2}, F (false) = {-1},
   * (don't care) = {-1, 0, 1, 2}."

This file gives that alphabet (`PV`), the 3x3 matrix of dimensions (`Mat`), single-row patterns
(`Row`), multi-row patterns read as "logical OR of each row" (`Pattern`), and a parser from the
textual form used in the tables (`parseCell`).  Geometry itself is not computed anywhere in this
translation: the matrix of two geometries is supplied by an oracle (see `Functions.lean`).
-/
namespace Owl2Verify.SemWeb.Full.GeoSparql

/-! ## 6.2 Namespaces, 6.3 placeholder IRIs -/

/-- 6.2 "The following IRI namespace prefixes are used throughout this document" (verbatim table). -/
def namespaces : List (String × String) :=
  [ ("ex", "http://example.com/"),
    ("geo", "http://www.opengis.net/ont/geosparql#"),
    ("geof", "http://www.opengis.net/def/function/geosparql/"),
    ("geor", "http://www.opengis.net/def/rule/geosparql/"),
    ("gml", "http://www.opengis.net/ont/gml#"),
    ("my", "http://example.org/ApplicationSchema#"),
    ("ogc", "http://www.opengis.net/"),
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("sf", "http://www.opengis.net/ont/sf#"),
    ("skos", "http://www.w3.org/2004/02/skos/core#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#") ]

/-- Look a prefix up in the 6.2 table. -/
def nsLookup (p : String) : Option String := (namespaces.find? (·.1 == p)).map (·.2)

/-- Expand a prefixed name `p:local`. -/
def expand (p l : String) : Option String := (nsLookup p).map (· ++ l)

def geoNS : String := "http://www.opengis.net/ont/geosparql#"
def geofNS : String := "http://www.opengis.net/def/function/geosparql/"
def georNS : String := "http://www.opengis.net/def/rule/geosparql/"
def sfNS : String := "http://www.opengis.net/ont/sf#"
def gmlNS : String := "http://www.opengis.net/ont/gml#"
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"
def owlNS : String := "http://www.w3.org/2002/07/owl#"

/-- 6.3 "All of these namespace prefixes ... resolve to resources that contain their namespace
content except for eg: (http://example.com/) ... and ogc: (http://www.opengis.net/)".
The placeholder prefixes named by 6.3. -/
def placeholderPrefixes : List String := ["eg", "ogc"]

theorem geo_prefix : expand "geo" "Feature" = some (geoNS ++ "Feature") := by decide
theorem geof_prefix : nsLookup "geof" = some geofNS := by decide

/-- 6.3 names a placeholder prefix `eg:` that the 6.2 table does not contain (the table has `ex:`
for the same IRI).  Observation 1. -/
theorem placeholder_eg_not_in_table : nsLookup "eg" = none ∧ nsLookup "ex" = some "http://example.com/" := by
  decide

/-- 10.8.1.1 / Req 15, Req 26, Req 31: the CRS84 IRI. -/
def crs84 : String := "http://www.opengis.net/def/crs/OGC/1.3/CRS84"

/-! ## DE-9IM dimensions and pattern values (Clause 9 preamble, Clause 11 preamble) -/

/-- The value of one cell of a DE-9IM matrix: the dimension of an intersection, `-1` for empty. -/
inductive Dim where
  | empty | d0 | d1 | d2
  deriving DecidableEq, Repr

def Dim.all : List Dim := [.empty, .d0, .d1, .d2]

/-- The integer the document writes for a dimension ("-1 (empty), 0, 1, 2"). -/
def Dim.toInt : Dim → Int
  | .empty => -1 | .d0 => 0 | .d1 => 1 | .d2 => 2

/-- A pattern value: `T`, `F`, `*` or one of the digits `0`, `1`, `2`.  (The document also lists
"-1 (empty)" among the pattern values; it has no one-character spelling and is the same set as
`F`.) -/
inductive PV where
  | T | F | any | p0 | p1 | p2
  deriving DecidableEq, Repr

/-- "T (true) = {0, 1, 2}, F (false) = {-1}, * (don't care) = {-1, 0, 1, 2}" and a digit stands for
itself. -/
def PV.allows : PV → Dim → Bool
  | .T, .empty => false
  | .T, _ => true
  | .F, .empty => true
  | .F, _ => false
  | .any, _ => true
  | .p0, d => d == .d0
  | .p1, d => d == .d1
  | .p2, d => d == .d2

/-- The set a pattern value denotes, as a list of dimensions. -/
def PV.denote (p : PV) : List Dim := Dim.all.filter p.allows

theorem PV.T_denote : PV.T.denote = [.d0, .d1, .d2] := by decide
theorem PV.F_denote : PV.F.denote = [.empty] := by decide
theorem PV.any_denote : PV.any.denote = Dim.all := by decide

def PV.ofChar? : Char → Option PV
  | 'T' => some .T | 'F' => some .F | '*' => some .any
  | '0' => some .p0 | '1' => some .p1 | '2' => some .p2
  | _ => none

def PV.toChar : PV → Char
  | .T => 'T' | .F => 'F' | .any => '*' | .p0 => '0' | .p1 => '1' | .p2 => '2'

/-- A DE-9IM matrix, cells in the usual row-major order: interior, boundary, exterior of the first
geometry against interior, boundary, exterior of the second. -/
structure Mat where
  ii : Dim
  ib : Dim
  ie : Dim
  bi : Dim
  bb : Dim
  be : Dim
  ei : Dim
  eb : Dim
  ee : Dim
  deriving DecidableEq, Repr

def Mat.toList (m : Mat) : List Dim := [m.ii, m.ib, m.ie, m.bi, m.bb, m.be, m.ei, m.eb, m.ee]

/-- The matrix of `(b, a)` is the transpose of the matrix of `(a, b)`. -/
def Mat.transpose (m : Mat) : Mat := ⟨m.ii, m.bi, m.ei, m.ib, m.bb, m.eb, m.ie, m.be, m.ee⟩

theorem Mat.transpose_transpose (m : Mat) : m.transpose.transpose = m := by
  cases m; rfl

/-- A single-row DE-9IM intersection pattern (nine pattern values). -/
structure Row where
  ii : PV
  ib : PV
  ie : PV
  bi : PV
  bb : PV
  be : PV
  ei : PV
  eb : PV
  ee : PV
  deriving DecidableEq, Repr

def Row.toList (r : Row) : List PV := [r.ii, r.ib, r.ie, r.bi, r.bb, r.be, r.ei, r.eb, r.ee]

def Row.toString (r : Row) : String := String.ofList (r.toList.map PV.toChar)

/-- A matrix matches a single-row pattern when every cell is allowed. -/
def Row.matches (r : Row) (m : Mat) : Bool :=
  r.ii.allows m.ii && r.ib.allows m.ib && r.ie.allows m.ie &&
  r.bi.allows m.bi && r.bb.allows m.bb && r.be.allows m.be &&
  r.ei.allows m.ei && r.eb.allows m.eb && r.ee.allows m.ee

def Row.transpose (r : Row) : Row := ⟨r.ii, r.bi, r.ei, r.ib, r.bb, r.eb, r.ie, r.be, r.ee⟩

theorem Row.matches_transpose (r : Row) (m : Mat) :
    r.transpose.matches m.transpose = r.matches m := by
  cases r; cases m; simp only [Row.transpose, Mat.transpose, Row.matches]
  ac_rfl

/-- "Multi-row intersection patterns should be interpreted as a logical OR of each row." -/
abbrev Pattern := List Row

def Pattern.matches (p : Pattern) (m : Mat) : Bool := p.any (·.matches m)

/-! ## Parsing the textual pattern notation used in the tables -/

/-- Read nine pattern characters. -/
def rowOfChars : List Char → Option Row
  | [a, b, c, d, e, f, g, h, i] => do
    some ⟨← PV.ofChar? a, ← PV.ofChar? b, ← PV.ofChar? c, ← PV.ofChar? d, ← PV.ofChar? e,
      ← PV.ofChar? f, ← PV.ofChar? g, ← PV.ofChar? h, ← PV.ofChar? i⟩
  | _ => none

def parseRow (s : String) : Option Row := rowOfChars s.toList

/-- Split a character list at spaces (structural). -/
def splitSpaces : List Char → List (List Char) → List Char → List (List Char)
  | [], acc, cur => (if cur.isEmpty then acc else acc ++ [cur])
  | c :: cs, acc, cur =>
    if c == ' ' then splitSpaces cs (if cur.isEmpty then acc else acc ++ [cur]) []
    else splitSpaces cs acc (cur ++ [c])

/-- Strip one pair of enclosing parentheses. -/
def stripParens (l : List Char) : Option (List Char) :=
  match l with
  | '(' :: rest =>
    match rest.reverse with
    | ')' :: inner => some inner.reverse
    | _ => none
  | _ => none

/-- Parse a table cell such as `(T******** *T******* ***T***** ****T****)`: a parenthesised,
space-separated list of nine-character rows, read as their OR.  `none` if any row is not exactly
nine pattern characters. -/
def parseCell (s : String) : Option Pattern := do
  let inner ← stripParens s.toList
  let words := splitSpaces inner [] []
  if words.isEmpty then none else words.mapM rowOfChars

theorem parseCell_equals :
    parseCell "(TFFFTFFFT)" = some [⟨.T, .F, .F, .F, .T, .F, .F, .F, .T⟩] := by decide

theorem parseCell_intersects :
    (parseCell "(T******** *T******* ***T***** ****T****)").map List.length = some 4 := by decide

/-- A string of the wrong length is rejected. -/
theorem parseCell_rejects_ten : parseCell "(FF**FF****)" = none := by decide

/-! ## 11.2 `geof:relate` -/

/-- 11.2 Req 43: "Returns true if the spatial relationship between geom1 and geom2 corresponds to
one with acceptable values for the specified pattern-matrix. Otherwise, this function returns
false."  Given the matrix of the two geometries (computed by the oracle) and the pattern string.
`none` (an error, 10.9.1 "an argument of an unexpected type") if the string is not a pattern.
The document says the pattern consists "of T (true) and F (false) values"; we accept the full
alphabet T F * 0 1 2 that Simple Features allows (Observation 18). -/
def relateWith (m : Mat) (patternMatrix : String) : Option Bool :=
  (parseRow patternMatrix).map (·.matches m)

/-- The reading restricted to the letters the text names (only `T` and `F`). -/
def relateWithTF (m : Mat) (patternMatrix : String) : Option Bool :=
  match parseRow patternMatrix with
  | some r => if r.toList.all (fun p => p == .T || p == .F) then some (r.matches m) else none
  | none => none

end Owl2Verify.SemWeb.Full.GeoSparql
