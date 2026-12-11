import Owl2Verify.SemWeb.Full.DataCube.Constraints

/-!
  Owl2Verify.SemWeb.Full.DataCube.Example

  The running example of the document (life expectancy in Welsh unitary authorities, section 5.4
  and Appendix C), encoded as RDF graphs: the abbreviated cube of Appendix C, the supporting
  declarations that Appendix C says must be included (`sdmx-dimension:sex` and the code list of
  Example 14), and the smaller examples 4 to 17 of the document.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

def sdmxDimension (l : String) : Term := .iri ("http://purl.org/linked-data/sdmx/2009/dimension#" ++ l)
def sdmxAttribute (l : String) : Term := .iri ("http://purl.org/linked-data/sdmx/2009/attribute#" ++ l)
def sdmxMeasure (l : String) : Term := .iri ("http://purl.org/linked-data/sdmx/2009/measure#" ++ l)
def sdmxConcept (l : String) : Term := .iri ("http://purl.org/linked-data/sdmx/2009/concept#" ++ l)
def sdmxCode (l : String) : Term := .iri ("http://purl.org/linked-data/sdmx/2009/code#" ++ l)
def sdmxSubject (l : String) : Term := .iri ("http://purl.org/linked-data/sdmx/2009/subject#" ++ l)
def exGeo (l : String) : Term := .iri ("http://example.org/geo#" ++ l)
def orgNs (l : String) : Term := .iri ("http://www.w3.org/ns/org#" ++ l)
def admingeo (l : String) : Term := .iri ("http://data.ordnancesurvey.co.uk/ontology/admingeo/" ++ l)
def interval (l : String) : Term := .iri ("http://reference.data.gov.uk/def/intervals/" ++ l)
/-- `<http://reference.data.gov.uk/id/gregorian-interval/YYYY-01-01T00:00:00/P3Y>` -/
def period (y : String) : Term :=
  .iri ("http://reference.data.gov.uk/id/gregorian-interval/" ++ y ++ "-01-01T00:00:00/P3Y")
def year : Term := .iri "http://dbpedia.org/resource/Year"

def en (s : String) : Term := .lit s (nsRdf ++ "langString") "en"
def dec (s : String) : Term := typed s "decimal"
def int (n : Nat) : Term := typed (toString n) "integer"
def bn (s : String) : Term := .bnode s

/-! ## Appendix C: the complete example, abbreviated form -/

/-- The six columns of the table of 5.4: slice number, period, sex code, and the four values
(Newport, Cardiff, Monmouthshire, Merthyr Tydfil). -/
def columns : List (String × String × String × List String) :=
  [("1", "2004", "sex-M", ["76.7", "78.7", "76.6", "75.5"]),
   ("2", "2004", "sex-F", ["80.7", "83.3", "81.3", "79.1"]),
   ("3", "2005", "sex-M", ["77.1", "78.6", "76.5", "75.5"]),
   ("4", "2005", "sex-F", ["80.9", "83.7", "81.5", "79.4"]),
   ("5", "2006", "sex-M", ["77.0", "78.7", "76.6", "74.9"]),
   ("6", "2006", "sex-F", ["81.5", "83.4", "81.7", "79.6"])]

def areas : List String :=
  ["newport_00pr", "cardiff_00pt", "monmouthshire_00pp", "merthyr_tdfil_00ph"]

/-- The slice `eg:slice<c>` of Appendix C with its four observations `eg:o<c><r>`. -/
def columnTriples (ds : Term) (areaList : List String)
    (c : String × String × String × List String) : Graph :=
  let (n, y, sx, vals) := c
  let sl := eg ("slice" ++ n)
  let obsIds := (List.range areaList.length).map (fun r => eg ("o" ++ n ++ toString (r + 1)))
  [(sl, rdfType, qb "Slice"), (sl, qb "sliceStructure", eg "sliceByRegion"),
   (sl, eg "refPeriod", period y), (sl, sdmxDimension "sex", sdmxCode sx)] ++
  obsIds.map (fun o => (sl, qb "observation", o)) ++
  ((obsIds.zip (areaList.zip vals)).flatMap (fun (o, a, v) =>
    [(o, rdfType, qb "Observation"), (o, qb "dataSet", ds),
     (o, eg "refArea", exGeo a), (o, eg "lifeExpectancy", dec v)]))

/-- Appendix C ("This is a complete Data Cube encoding of the running example ... It uses the
abbreviated format"), triple by triple. -/
def appendixCOf (cols : List (String × String × String × List String)) (areaList : List String) :
    Graph :=
  let ds := eg "dataset-le3"
  let dsd := eg "dsd-le3"
  [-- Data Set
   (ds, rdfType, qb "DataSet"),
   (ds, dct "title", en "Life expectancy"),
   (ds, rdfs "label", en "Life expectancy"),
   (ds, rdfs "comment", en "Life expectancy within Welsh Unitary authorities - extracted from Stats Wales"),
   (ds, dct "description", en "Life expectancy within Welsh Unitary authorities - extracted from Stats Wales"),
   (ds, dct "publisher", eg "organization"),
   (ds, dct "issued", typed "2010-08-11" "date"),
   (ds, dct "subject", sdmxSubject "3.2"), (ds, dct "subject", sdmxSubject "1.4"),
   (ds, dct "subject", exGeo "wales"),
   (ds, qb "structure", dsd),
   (ds, sdmxAttribute "unitMeasure", year)] ++
  (cols.map (fun c => (ds, qb "slice", eg ("slice" ++ c.1)))) ++
  [(eg "organization", rdfType, orgNs "Organization"), (eg "organization", rdfType, foaf "Agent"),
   (eg "organization", rdfs "label", en "Example org"),
   -- Data structure definition
   (dsd, rdfType, qb "DataStructureDefinition"),
   (dsd, qb "component", bn "c1"), (dsd, qb "component", bn "c2"), (dsd, qb "component", bn "c3"),
   (bn "c1", qb "dimension", eg "refArea"), (bn "c1", qb "order", int 1),
   (bn "c2", qb "dimension", eg "refPeriod"), (bn "c2", qb "order", int 2),
   (bn "c2", qb "componentAttachment", qb "Slice"),
   (bn "c3", qb "dimension", sdmxDimension "sex"), (bn "c3", qb "order", int 3),
   (bn "c3", qb "componentAttachment", qb "Slice"),
   (dsd, qb "component", bn "c4"), (bn "c4", qb "measure", eg "lifeExpectancy"),
   (dsd, qb "component", bn "c5"), (bn "c5", qb "attribute", sdmxAttribute "unitMeasure"),
   (bn "c5", qb "componentRequired", trueLit), (bn "c5", qb "componentAttachment", qb "DataSet"),
   (dsd, qb "sliceKey", eg "sliceByRegion"),
   (eg "sliceByRegion", rdfType, qb "SliceKey"),
   (eg "sliceByRegion", rdfs "label", en "slice by region"),
   (eg "sliceByRegion", rdfs "comment", en "Slice by grouping regions together, fixing sex and time values"),
   (eg "sliceByRegion", qb "componentProperty", eg "refPeriod"),
   (eg "sliceByRegion", qb "componentProperty", sdmxDimension "sex"),
   -- Dimensions and measures
   (eg "refPeriod", rdfType, rdf "Property"), (eg "refPeriod", rdfType, qb "DimensionProperty"),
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
   (eg "lifeExpectancy", rdfs "range", xsd "decimal")] ++
  cols.flatMap (columnTriples ds areaList)

/-- Appendix C itself: six slices and four areas, 24 observations. -/
def appendixC : Graph := appendixCOf columns areas

/-- A reduced version of Appendix C (two slices, two areas, 4 observations), with the same
structure, small enough for kernel evaluation (`decide`). -/
def appendixCMini : Graph := appendixCOf (columns.take 2) (areas.take 2)

/-- "It passes all the integrity checks (when the declaration of sdmx-dimension:sex is included
from http://purl.org/linked-data/sdmx/2009/dimension)": my reconstruction of that declaration
(a coded dimension with the class and code list of Example 14); the real file is not part of the
specification and was not fetched. -/
def sexDeclaration : Graph :=
  [(sdmxDimension "sex", rdfType, rdf "Property"), (sdmxDimension "sex", rdfType, qb "DimensionProperty"),
   (sdmxDimension "sex", rdfType, qb "CodedProperty"),
   (sdmxDimension "sex", qb "concept", sdmxConcept "sex"),
   (sdmxDimension "sex", qb "codeList", sdmxCode "sex"),
   (sdmxDimension "sex", rdfs "range", sdmxCode "Sex")]

/-- Example 14, the SDMX code list for sex (the part used by the running example). -/
def sexCodeList : Graph :=
  [(sdmxCode "sex", rdfType, skos "ConceptScheme"),
   (sdmxCode "sex", skos "hasTopConcept", sdmxCode "sex-F"),
   (sdmxCode "sex", skos "hasTopConcept", sdmxCode "sex-M"),
   (sdmxCode "Sex", rdfType, rdfs "Class"), (sdmxCode "Sex", rdfType, owl "Class"),
   (sdmxCode "Sex", rdfs "subClassOf", skos "Concept"),
   (sdmxCode "sex-F", rdfType, skos "Concept"), (sdmxCode "sex-F", rdfType, sdmxCode "Sex"),
   (sdmxCode "sex-F", skos "topConceptOf", sdmxCode "sex"),
   (sdmxCode "sex-F", skos "inScheme", sdmxCode "sex"),
   (sdmxCode "sex-M", rdfType, skos "Concept"), (sdmxCode "sex-M", rdfType, sdmxCode "Sex"),
   (sdmxCode "sex-M", skos "topConceptOf", sdmxCode "sex"),
   (sdmxCode "sex-M", skos "inScheme", sdmxCode "sex")]

/-- The graph on which the constraints are checked for the running example: Appendix C, the
declaration of `sdmx-dimension:sex` and the code list. (The published vocabulary is not needed:
the example does not use `qb:measureType`.) -/
def runningExample : Graph := appendixC ++ sexDeclaration ++ sexCodeList

/-- The reduced example together with the declarations. -/
def miniExample : Graph := appendixCMini ++ sexDeclaration ++ sexCodeList

end Owl2Verify.SemWeb.Full.DataCube
