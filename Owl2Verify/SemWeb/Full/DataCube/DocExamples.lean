import Owl2Verify.SemWeb.Full.DataCube.Violations

/-!
  Owl2Verify.SemWeb.Full.DataCube.DocExamples

  The numbered examples of the document (sections 6.3 to 8.3) encoded as graphs, and the
  recommended metadata of section 9.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-! ## Examples 1 to 4, 9 and 10: dimensions, measure, DSD, normalized and abbreviated data set -/

/-- Examples 1 to 3 and the sex dimension: the component properties of the running example
(`sdmx-attribute:unitMeasure` is declared as an attribute, `sdmx-dimension:sex` as in
`sexDeclaration`). -/
def ex1to3 : Graph :=
  [(eg "refPeriod", rdfType, rdf "Property"), (eg "refPeriod", rdfType, qb "DimensionProperty"),
   (eg "refPeriod", rdfs "label", en "reference period"),
   (eg "refPeriod", rdfs "subPropertyOf", sdmxDimension "refPeriod"),
   (eg "refPeriod", rdfs "range", interval "Interval"),
   (eg "refPeriod", qb "concept", sdmxConcept "refPeriod"),
   (eg "refArea", rdfType, rdf "Property"), (eg "refArea", rdfType, qb "DimensionProperty"),
   (eg "refArea", rdfs "label", en "reference area"),
   (eg "refArea", rdfs "subPropertyOf", sdmxDimension "refArea"),
   (eg "refArea", rdfs "range", admingeo "UnitaryAuthority"),
   (eg "refArea", qb "concept", sdmxConcept "refArea"),
   (eg "lifeExpectancy", rdfType, rdf "Property"), (eg "lifeExpectancy", rdfType, qb "MeasureProperty"),
   (eg "lifeExpectancy", rdfs "label", en "life expectancy"),
   (eg "lifeExpectancy", rdfs "subPropertyOf", sdmxMeasure "obsValue"),
   (eg "lifeExpectancy", rdfs "range", xsd "decimal")]

/-- Example 4: the data structure definition `eg:dsd-le`. -/
def ex4 : Graph :=
  [(eg "dsd-le", rdfType, qb "DataStructureDefinition"),
   (eg "dsd-le", qb "component", bn "e4a"), (bn "e4a", qb "dimension", eg "refArea"),
   (bn "e4a", qb "order", int 1),
   (eg "dsd-le", qb "component", bn "e4b"), (bn "e4b", qb "dimension", eg "refPeriod"),
   (bn "e4b", qb "order", int 2),
   (eg "dsd-le", qb "component", bn "e4c"), (bn "e4c", qb "dimension", sdmxDimension "sex"),
   (bn "e4c", qb "order", int 3),
   (eg "dsd-le", qb "component", bn "e4d"), (bn "e4d", qb "measure", eg "lifeExpectancy"),
   (eg "dsd-le", qb "component", bn "e4e"), (bn "e4e", qb "attribute", sdmxAttribute "unitMeasure"),
   (bn "e4e", qb "componentRequired", trueLit), (bn "e4e", qb "componentAttachment", qb "DataSet")]

/-- The first three observations of Example 9 (`eg:o1`, `eg:o2`, `eg:o3`; the other cells of the
table are elided by "..." in the document): the normalized form, with the unit on every
observation. -/
def ex9Obs : Graph :=
  [("o1", "newport_00pr", "76.7"), ("o2", "cardiff_00pt", "78.7"),
   ("o3", "monmouthshire_00pp", "76.6")].flatMap (fun (o, a, v) =>
    [(eg o, rdfType, qb "Observation"), (eg o, qb "dataSet", eg "dataset-le1"),
     (eg o, eg "refArea", exGeo a), (eg o, eg "refPeriod", period "2004"),
     (eg o, sdmxDimension "sex", sdmxCode "sex-M"), (eg o, sdmxAttribute "unitMeasure", year),
     (eg o, eg "lifeExpectancy", dec v)])

/-- Example 9: the data set and its observations in normalized form. -/
def ex9 : Graph :=
  [(eg "dataset-le1", rdfType, qb "DataSet"), (eg "dataset-le1", rdfs "label", en "Life expectancy"),
   (eg "dataset-le1", rdfs "comment", en "Life expectancy within Welsh Unitary authorities - extracted from Stats Wales"),
   (eg "dataset-le1", qb "structure", eg "dsd-le")] ++ ex9Obs

/-- Example 10: the abbreviated form, with the unit of measure on the data set. -/
def ex10 : Graph :=
  [(eg "dataset-le1", rdfType, qb "DataSet"), (eg "dataset-le1", rdfs "label", en "Life expectancy"),
   (eg "dataset-le1", rdfs "comment", en "Life expectancy within Welsh Unitary authorities - extracted from Stats Wales"),
   (eg "dataset-le1", qb "structure", eg "dsd-le"),
   (eg "dataset-le1", sdmxAttribute "unitMeasure", year)] ++
  (ex9Obs.filter (fun t => t.2.1 != sdmxAttribute "unitMeasure"))

/-- The surroundings that Examples 4, 9 and 10 need: Examples 1 to 3, the dimension `sex`
and its code list, Example 4. -/
def ex4Context : Graph := ex1to3 ++ sexDeclaration ++ sexCodeList ++ ex4

/-! ## Examples 5 to 8: multiple measures -/

def egMeasure (l : String) : Term := .iri ("http://example.org/measure#" ++ l)
def refTime : Term := sdmxDimension "refTime"

/-- The component properties of the shipment examples. -/
def shipmentProps : Graph :=
  [(refTime, rdfType, qb "DimensionProperty"), (refTime, rdfs "range", xsd "date"),
   (egMeasure "quantity", rdfType, qb "MeasureProperty"),
   (egMeasure "weight", rdfType, qb "MeasureProperty")]

/-- Examples 5 and 6: the multi-measure approach (one observation carries both measures). -/
def ex5_6 : Graph := shipmentProps ++
  [(eg "dsd1", rdfType, qb "DataStructureDefinition"),
   (eg "dsd1", rdfs "comment", en "shipments by time (multiple measures approach)"),
   (eg "dsd1", qb "component", bn "e5a"), (bn "e5a", qb "dimension", refTime),
   (eg "dsd1", qb "component", bn "e5b"), (bn "e5b", qb "measure", egMeasure "quantity"),
   (eg "dsd1", qb "component", bn "e5c"), (bn "e5c", qb "measure", egMeasure "weight"),
   (eg "dataset1", rdfType, qb "DataSet"), (eg "dataset1", qb "structure", eg "dsd1"),
   (eg "obs1a", rdfType, qb "Observation"), (eg "obs1a", qb "dataSet", eg "dataset1"),
   (eg "obs1a", refTime, typed "2010-07-30" "date"),
   (eg "obs1a", egMeasure "weight", dec "1.3"), (eg "obs1a", egMeasure "quantity", int 42)]

/-- Example 7: the data structure definition with a measure dimension. -/
def ex7 : Graph := shipmentProps ++
  [(eg "dsd2", rdfType, qb "DataStructureDefinition"),
   (eg "dsd2", rdfs "comment", en "shipments by time (measure dimension approach)"),
   (eg "dsd2", qb "component", bn "e7a"), (bn "e7a", qb "dimension", refTime),
   (eg "dsd2", qb "component", bn "e7b"), (bn "e7b", qb "measure", egMeasure "quantity"),
   (eg "dsd2", qb "component", bn "e7c"), (bn "e7c", qb "measure", egMeasure "weight"),
   (eg "dsd2", qb "component", bn "e7d"), (bn "e7d", qb "dimension", qb "measureType")]

/-- Example 8, verbatim: the second observation has the date `"30-07-2010"^^xsd:date`
(Observation 6). -/
def ex8 : Graph := ex7 ++
  [(eg "dataset2", rdfType, qb "DataSet"), (eg "dataset2", qb "structure", eg "dsd2"),
   (eg "obs2a", rdfType, qb "Observation"), (eg "obs2a", qb "dataSet", eg "dataset2"),
   (eg "obs2a", refTime, typed "2010-07-30" "date"),
   (eg "obs2a", qb "measureType", egMeasure "weight"), (eg "obs2a", egMeasure "weight", dec "1.3"),
   (eg "obs2b", rdfType, qb "Observation"), (eg "obs2b", qb "dataSet", eg "dataset2"),
   (eg "obs2b", refTime, typed "30-07-2010" "date"),
   (eg "obs2b", qb "measureType", egMeasure "quantity"), (eg "obs2b", egMeasure "quantity", int 42)]

/-- Example 8 with the date of `eg:obs2b` corrected to `"2010-07-30"`. -/
def ex8Fixed : Graph :=
  ex8.map (fun t => if t == (eg "obs2b", refTime, typed "30-07-2010" "date")
    then (eg "obs2b", refTime, typed "2010-07-30" "date") else t)

/-- The two statements about `qb:measureType` of the vocabulary file, needed by IC-4 when the
DSD uses `qb:dimension qb:measureType`. -/
def measureTypeDecl : Graph :=
  [(qb "measureType", rdfs "range", qb "MeasureProperty")]

/-! ## Examples 11 to 13: slices -/

/-- Examples 11 and 12 (with the data structure definition of Example 11 under the name
`eg:dsd-le-slice1`, which Example 12 spells `eg:dsd-le-slice2`: Observation 7; the two members
of Example 11 are separated by `;` in the document, read as `,`).  One slice with three
observations; the dimension values are repeated on the observations. -/
def ex11_12 : Graph := ex1to3 ++ sexDeclaration ++ sexCodeList ++
  [(eg "sliceByRegion", rdfType, qb "SliceKey"),
   (eg "sliceByRegion", rdfs "label", en "slice by region"),
   (eg "sliceByRegion", rdfs "comment", en "Slice by grouping regions together, fixing sex and time values"),
   (eg "sliceByRegion", qb "componentProperty", eg "refPeriod"),
   (eg "sliceByRegion", qb "componentProperty", sdmxDimension "sex"),
   (eg "dsd-le-slice1", rdfType, qb "DataStructureDefinition"),
   (eg "dsd-le-slice1", qb "component", bn "e11a"), (bn "e11a", qb "dimension", eg "refArea"),
   (bn "e11a", qb "order", int 1),
   (eg "dsd-le-slice1", qb "component", bn "e11b"), (bn "e11b", qb "dimension", eg "refPeriod"),
   (bn "e11b", qb "order", int 2),
   (eg "dsd-le-slice1", qb "component", bn "e11c"), (bn "e11c", qb "dimension", sdmxDimension "sex"),
   (bn "e11c", qb "order", int 3),
   (eg "dsd-le-slice1", qb "component", bn "e11d"), (bn "e11d", qb "measure", eg "lifeExpectancy"),
   (eg "dsd-le-slice1", qb "component", bn "e11e"),
   (bn "e11e", qb "attribute", sdmxAttribute "unitMeasure"),
   (bn "e11e", qb "componentAttachment", qb "DataSet"),
   (eg "dsd-le-slice1", qb "sliceKey", eg "sliceByRegion"),
   (eg "dataset-le2", rdfType, qb "DataSet"), (eg "dataset-le2", rdfs "label", en "Life expectancy"),
   (eg "dataset-le2", rdfs "comment", en "Life expectancy within Welsh Unitary authorities - extracted from Stats Wales"),
   (eg "dataset-le2", qb "structure", eg "dsd-le-slice1"),
   (eg "dataset-le2", sdmxAttribute "unitMeasure", year), (eg "dataset-le2", qb "slice", eg "slice2"),
   (eg "slice2", rdfType, qb "Slice"), (eg "slice2", qb "sliceStructure", eg "sliceByRegion"),
   (eg "slice2", eg "refPeriod", period "2004"), (eg "slice2", sdmxDimension "sex", sdmxCode "sex-M"),
   (eg "slice2", qb "observation", eg "o1b"), (eg "slice2", qb "observation", eg "o2b"),
   (eg "slice2", qb "observation", eg "o3b")] ++
  [("o1b", "newport_00pr", "76.7"), ("o2b", "cardiff_00pt", "78.7"),
   ("o3b", "monmouthshire_00pp", "76.6")].flatMap (fun (o, a, v) =>
    [(eg o, rdfType, qb "Observation"), (eg o, qb "dataSet", eg "dataset-le2"),
     (eg o, eg "refArea", exGeo a), (eg o, eg "refPeriod", period "2004"),
     (eg o, sdmxDimension "sex", sdmxCode "sex-M"), (eg o, eg "lifeExpectancy", dec v)])

/-! ## Examples 14 to 17: code lists and hierarchies -/

/-- Example 15: a coded dimension. -/
def ex15 : Graph :=
  [(eg "sex", rdfType, qb "DimensionProperty"), (eg "sex", rdfType, qb "CodedProperty"),
   (eg "sex", qb "codeList", sdmxCode "sex"), (eg "sex", rdfs "range", sdmxCode "Sex")]

def spatial (l : String) : Term := .iri ("http://data.ordnancesurvey.co.uk/ontology/spatialrelations/" ++ l)
def osId (n : String) : Term := .iri ("http://data.ordnancesurvey.co.uk/id/" ++ n)

/-- Example 16: the geographic hierarchy of Great Britain (eleven roots). -/
def ex16 : Graph :=
  [(eg "GBgeoHierarchy", rdfType, qb "HierarchicalCodeList"),
   (eg "GBgeoHierarchy", rdfs "label", en "Geographic Hierarchy for Great Britain")] ++
  ["7000000000041427", "7000000000041426", "7000000000041421", "7000000000041430",
   "7000000000041423", "7000000000041425", "7000000000041428", "7000000000041431",
   "7000000000041422", "7000000000041424", "7000000000041429"].map
    (fun r => (eg "GBgeoHierarchy", qb "hierarchyRoot", osId r)) ++
  [(eg "GBgeoHierarchy", qb "parentChildProperty", spatial "contains"),
   (eg "geoDimension", rdfType, qb "DimensionProperty"),
   (eg "geoDimension", qb "codeList", eg "GBgeoHierarchy")]

/-- Example 17: a hierarchy given by a child-to-parent property. -/
def ex17 : Graph :=
  [(eg "GBgeoHierarchy", rdfType, qb "HierarchicalCodeList"),
   (eg "GBgeoHierarchy", qb "parentChildProperty", bn "e17"),
   (bn "e17", owl "inverseOf", spatial "within")]

/-! ## Section 9: recommended metadata -/

/-- 9: "The recommend core set of metadata terms is: dct:title, rdfs:label, dct:description,
rdfs:comment, dct:issued, dct:modified, dct:subject, dct:publisher, dct:license". -/
def recommendedMetadata : List Term :=
  [dct "title", rdfs "label", dct "description", rdfs "comment", dct "issued", dct "modified",
   dct "subject", dct "publisher", dct "license"]

/-- The recommended metadata terms that a data set lacks (section 9 uses SHOULD). -/
def missingMetadata (g : Graph) (ds : Term) : List Term :=
  recommendedMetadata.filter (fun p => (objs g ds p).isEmpty)

end Owl2Verify.SemWeb.Full.DataCube
