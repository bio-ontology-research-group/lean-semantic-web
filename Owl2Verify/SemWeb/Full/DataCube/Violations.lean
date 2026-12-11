import Owl2Verify.SemWeb.Full.DataCube.Example

/-!
  Owl2Verify.SemWeb.Full.DataCube.Violations

  One minimal violating graph per integrity constraint (section 11.1), each obtained from a
  small well-formed base cube by adding or removing a few triples, and the minimal good cubes
  for the measure dimension, slices, code lists and hierarchies.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-- The vocabulary of the small cubes. -/
def dsB : Term := eg "ds"
def dsdB : Term := eg "dsd"
def dimB : Term := eg "dim"
def mB : Term := eg "m"
def aB : Term := eg "attr"
def o1 : Term := eg "o1"
def o2 : Term := eg "o2"
def o3 : Term := eg "o3"

/-- A minimal well-formed cube in normal form: one data set, a DSD with one dimension (with a
range), one measure and one required attribute, and two observations. -/
def baseCube : Graph :=
  [(dsB, rdfType, qb "DataSet"), (dsB, qb "structure", dsdB),
   (dsdB, rdfType, qb "DataStructureDefinition"),
   (dsdB, qb "component", bn "cs1"), (bn "cs1", qb "componentProperty", dimB),
   (dsdB, qb "component", bn "cs2"), (bn "cs2", qb "componentProperty", mB),
   (dsdB, qb "component", bn "cs3"), (bn "cs3", qb "componentProperty", aB),
   (bn "cs3", qb "componentRequired", trueLit),
   (dimB, rdfType, qb "DimensionProperty"), (dimB, rdfs "range", xsd "integer"),
   (mB, rdfType, qb "MeasureProperty"), (aB, rdfType, qb "AttributeProperty"),
   (o1, rdfType, qb "Observation"), (o1, qb "dataSet", dsB),
   (o1, dimB, int 1), (o1, mB, int 10), (o1, aB, typed "x" "string"),
   (o2, rdfType, qb "Observation"), (o2, qb "dataSet", dsB),
   (o2, dimB, int 2), (o2, mB, int 11), (o2, aB, typed "x" "string")]

/-- A complete third observation for the base cube. -/
def completeO3 : Graph :=
  [(o3, rdfType, qb "Observation"), (o3, qb "dataSet", dsB), (o3, dimB, int 3), (o3, mB, int 12),
   (o3, aB, typed "x" "string")]

/-- A slice key `eg:sk` on the dimension, attached to the DSD. -/
def sliceKeyB : Graph :=
  [(eg "sk", rdfType, qb "SliceKey"), (eg "sk", qb "componentProperty", dimB),
   (dsdB, qb "sliceKey", eg "sk")]


/-! ## Minimal measure-dimension cube -/

def tB : Term := eg "time"
def m1B : Term := eg "m1"
def m2B : Term := eg "m2"
def dsd2 : Term := eg "dsd2"
def ds2 : Term := eg "ds2"

/-- A minimal well-formed cube with a measure dimension (6.5, Examples 7 and 8): one dimension
`eg:time`, the measure dimension `qb:measureType`, two measures; two observations at the same
point, one for each measure.  The two statements about `qb:measureType` are those of the
published vocabulary. -/
def measureDimCube : Graph :=
  [(ds2, rdfType, qb "DataSet"), (ds2, qb "structure", dsd2),
   (dsd2, rdfType, qb "DataStructureDefinition"),
   (dsd2, qb "component", bn "ms1"), (bn "ms1", qb "componentProperty", tB),
   (dsd2, qb "component", bn "ms2"), (bn "ms2", qb "componentProperty", qb "measureType"),
   (dsd2, qb "component", bn "ms3"), (bn "ms3", qb "componentProperty", m1B),
   (dsd2, qb "component", bn "ms4"), (bn "ms4", qb "componentProperty", m2B),
   (tB, rdfType, qb "DimensionProperty"), (tB, rdfs "range", xsd "date"),
   (qb "measureType", rdfType, qb "DimensionProperty"),
   (qb "measureType", rdfs "range", qb "MeasureProperty"),
   (m1B, rdfType, qb "MeasureProperty"), (m2B, rdfType, qb "MeasureProperty"),
   (eg "a", rdfType, qb "Observation"), (eg "a", qb "dataSet", ds2),
   (eg "a", tB, typed "2010-07-30" "date"), (eg "a", qb "measureType", m1B),
   (eg "a", m1B, int 42),
   (eg "b", rdfType, qb "Observation"), (eg "b", qb "dataSet", ds2),
   (eg "b", tB, typed "2010-07-30" "date"), (eg "b", qb "measureType", m2B),
   (eg "b", m2B, dec "1.3")]

/-! ## Hierarchies and code lists -/

def hB : Term := eg "hierarchy"
def pB : Term := eg "contains"
def schemeB : Term := eg "scheme"

/-- The base cube with the dimension coded by an `qb:HierarchicalCodeList` along the IRI property
`eg:contains` (the values of the dimension are IRIs: root `eg:v1`, child `eg:v2`). -/
def hierCube : Graph :=
  (baseCube.filter (fun t => !(t.1 == o1 && t.2.1 == dimB) && !(t.1 == o2 && t.2.1 == dimB))) ++
  [(o1, dimB, eg "v1"), (o2, dimB, eg "v2"),
   (dimB, qb "codeList", hB), (hB, rdfType, qb "HierarchicalCodeList"),
   (hB, qb "hierarchyRoot", eg "v1"), (hB, qb "parentChildProperty", pB),
   (eg "v1", pB, eg "v2")]

/-- The same with the inverse property: `qb:parentChildProperty [owl:inverseOf eg:within]`. -/
def hierCubeInv : Graph :=
  (baseCube.filter (fun t => !(t.1 == o1 && t.2.1 == dimB) && !(t.1 == o2 && t.2.1 == dimB))) ++
  [(o1, dimB, eg "v1"), (o2, dimB, eg "v2"),
   (dimB, qb "codeList", hB), (hB, rdfType, qb "HierarchicalCodeList"),
   (hB, qb "hierarchyRoot", eg "v1"), (hB, qb "parentChildProperty", bn "inv"),
   (bn "inv", owl "inverseOf", eg "within"),
   (eg "v2", eg "within", eg "v1")]

/-- The base cube with the dimension coded by a `skos:ConceptScheme`. -/
def schemeCube : Graph :=
  (baseCube.filter (fun t => !(t.1 == o1 && t.2.1 == dimB) && !(t.1 == o2 && t.2.1 == dimB))) ++
  [(o1, dimB, eg "v1"), (o2, dimB, eg "v2"),
   (dimB, qb "codeList", schemeB), (schemeB, rdfType, skos "ConceptScheme"),
   (eg "v1", rdfType, skos "Concept"), (eg "v1", skos "inScheme", schemeB),
   (eg "v2", rdfType, skos "Concept"), (eg "v2", skos "inScheme", schemeB)]

/-- The base cube with the dimension coded by a `skos:Collection`. -/
def collectionCube : Graph :=
  (baseCube.filter (fun t => !(t.1 == o1 && t.2.1 == dimB) && !(t.1 == o2 && t.2.1 == dimB))) ++
  [(o1, dimB, eg "v1"), (o2, dimB, eg "v2"),
   (dimB, qb "codeList", eg "coll"), (eg "coll", rdfType, skos "Collection"),
   (eg "coll", skos "member", eg "sub"), (eg "sub", skos "member", eg "v1"),
   (eg "coll", skos "member", eg "v2"),
   (eg "v1", rdfType, skos "Concept"), (eg "v2", rdfType, skos "Concept")]


/-! ## One minimal violating graph per constraint -/

/-- IC-0: an ill-typed literal (`"abc"^^xsd:integer`) in the base cube. -/
def v0 : Graph := baseCube ++ [(o1, eg "note", typed "abc" "integer")]

/-- IC-1: an observation without a data set. -/
def v1 : Graph := baseCube ++ [(o3, rdfType, qb "Observation")]

/-- IC-1 (second arm): an observation with two data sets. -/
def v1b : Graph := baseCube ++ [(o1, qb "dataSet", eg "ds-other")]

/-- IC-2: a data set without a structure. -/
def v2 : Graph := baseCube ++ [(eg "ds-other", rdfType, qb "DataSet")]

/-- IC-2 (second arm): a data set with two structures. -/
def v2b : Graph := baseCube ++ [(dsB, qb "structure", eg "dsd-other")]

/-- IC-3: a DSD without a measure (the measure component is removed). -/
def v3 : Graph :=
  baseCube.filter (fun t => !(t == (dsdB, qb "component", bn "cs2")) &&
    !(t == (bn "cs2", qb "componentProperty", mB)))

/-- IC-4: a dimension without a range. -/
def v4 : Graph := baseCube ++ [(eg "dim2", rdfType, qb "DimensionProperty")]

/-- IC-5: a dimension with range `skos:Concept` and no code list. -/
def v5 : Graph := v4 ++ [(eg "dim2", rdfs "range", skos "Concept")]

/-- IC-6: a dimension marked as optional. -/
def v6 : Graph := baseCube ++
  [(dsdB, qb "component", bn "cs4"), (bn "cs4", qb "componentRequired", falseLit),
   (bn "cs4", qb "componentProperty", dimB)]

/-- IC-7: a slice key that no DSD uses. -/
def v7 : Graph := baseCube ++ [(eg "sk", rdfType, qb "SliceKey")]

/-- IC-8: a slice key whose dimension is not a component of its DSD. -/
def v8 : Graph := baseCube ++
  [(eg "sk", rdfType, qb "SliceKey"), (eg "sk", qb "componentProperty", eg "dimX"),
   (dsdB, qb "sliceKey", eg "sk")]

/-- IC-9: a slice without a slice structure. -/
def v9 : Graph := baseCube ++ [(eg "s1", rdfType, qb "Slice")]

/-- IC-9 (second arm): a slice with two slice keys. -/
def v9b : Graph := baseCube ++ sliceKeyB ++ [(eg "s1", rdfType, qb "Slice"),
  (eg "s1", qb "sliceStructure", eg "sk"), (eg "s1", qb "sliceStructure", eg "sk2"),
  (eg "s1", dimB, int 1)]

/-- IC-10: a slice that lacks a value for a dimension of its slice key. -/
def v10 : Graph := baseCube ++ sliceKeyB ++
  [(eg "s1", rdfType, qb "Slice"), (eg "s1", qb "sliceStructure", eg "sk")]

/-- IC-11: an observation without a value for the dimension. -/
def v11 : Graph := baseCube ++ [(o3, rdfType, qb "Observation"), (o3, qb "dataSet", dsB),
  (o3, mB, int 12), (o3, aB, typed "x" "string")]

/-- IC-12: two observations with the same dimension values. -/
def v12 : Graph := baseCube ++ [(o3, rdfType, qb "Observation"), (o3, qb "dataSet", dsB),
  (o3, dimB, int 1), (o3, mB, int 12), (o3, aB, typed "x" "string")]

/-- IC-13: an observation without the required attribute. -/
def v13 : Graph := baseCube ++ [(o3, rdfType, qb "Observation"), (o3, qb "dataSet", dsB),
  (o3, dimB, int 3), (o3, mB, int 12)]

/-- IC-14: an observation without the measure. -/
def v14 : Graph := baseCube ++ [(o3, rdfType, qb "Observation"), (o3, qb "dataSet", dsB),
  (o3, dimB, int 3), (o3, aB, typed "x" "string")]

/-- IC-15: an observation whose `qb:measureType` names a measure for which it has no value
(a second observation at the same point keeps IC-17 quiet). -/
def v15 : Graph := measureDimCube ++
  [(eg "c", rdfType, qb "Observation"), (eg "c", qb "dataSet", ds2),
   (eg "c", tB, typed "2010-07-31" "date"), (eg "c", qb "measureType", m1B),
   (eg "d", rdfType, qb "Observation"), (eg "d", qb "dataSet", ds2),
   (eg "d", tB, typed "2010-07-31" "date"), (eg "d", qb "measureType", m2B), (eg "d", m2B, dec "2.0")]

/-- IC-16: an observation with a value for a second measure. -/
def v16 : Graph := measureDimCube ++ [(eg "a", m2B, dec "2.0")]

/-- IC-17: a point of the cube with an observation for one measure only. -/
def v17 : Graph := measureDimCube.filter (fun t => t.1 != eg "b")

/-- IC-18: a slice of one data set containing an observation of another. -/
def v18 : Graph := baseCube ++ sliceKeyB ++
  [(eg "ds-other", rdfType, qb "DataSet"), (eg "ds-other", qb "structure", dsdB),
   (dsB, qb "slice", eg "s1"),
   (eg "s1", rdfType, qb "Slice"), (eg "s1", qb "sliceStructure", eg "sk"), (eg "s1", dimB, int 3),
   (eg "s1", qb "observation", o3),
   (o3, rdfType, qb "Observation"), (o3, qb "dataSet", eg "ds-other"),
   (o3, dimB, int 3), (o3, mB, int 12), (o3, aB, typed "x" "string")]

/-- IC-19 (concept scheme): a value that is not in the scheme. -/
def v19 : Graph := schemeCube.filter (fun t => !(t == (eg "v2", skos "inScheme", schemeB)))

/-- IC-19 (collection): a value that is not a member of the collection. -/
def v19b : Graph := collectionCube.filter (fun t => t.1 != eg "sub")

/-- IC-20: a value not reachable from the root along `eg:contains`. -/
def v20 : Graph := hierCube.filter (fun t => !(t == (eg "v1", pB, eg "v2")))

/-- IC-21: a value not reachable from the root along the inverse of `eg:within`. -/
def v21 : Graph := hierCubeInv.filter (fun t => !(t == (eg "v2", eg "within", eg "v1")))

end Owl2Verify.SemWeb.Full.DataCube
