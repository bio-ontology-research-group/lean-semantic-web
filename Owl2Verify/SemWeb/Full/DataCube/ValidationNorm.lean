import Owl2Verify.SemWeb.Full.DataCube.ValidationIc

/-!
  Owl2Verify.SemWeb.Full.DataCube.ValidationNorm

  Checks of the normalization algorithm (section 10.1), of the definition of well-formed cubes
  (section 11), of the document's examples, and of the running example of Appendix C.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-! ## The six statements of Phase 1, one by one -/

theorem p1_observation_test :
    (p1_observation.apply [(eg "s", qb "observation", eg "o")]).contains
      (eg "o", rdfType, qb "Observation") = true := by decide +kernel

theorem p1_dataSet_test :
    ((p1_dataSet.apply [(eg "o", qb "dataSet", eg "d")]).contains (eg "o", rdfType, qb "Observation") &&
     (p1_dataSet.apply [(eg "o", qb "dataSet", eg "d")]).contains (eg "d", rdfType, qb "DataSet"))
      = true := by decide +kernel

theorem p1_slice_test :
    (p1_slice.apply [(eg "d", qb "slice", eg "s")]).contains (eg "s", rdfType, qb "Slice") = true := by
  decide +kernel

theorem p1_dimension_test :
    ((p1_dimension.apply [(eg "cs", qb "dimension", eg "p")]).contains
        (eg "cs", qb "componentProperty", eg "p") &&
     (p1_dimension.apply [(eg "cs", qb "dimension", eg "p")]).contains
        (eg "p", rdfType, qb "DimensionProperty")) = true := by decide +kernel

theorem p1_measure_test :
    ((p1_measure.apply [(eg "cs", qb "measure", eg "p")]).contains
        (eg "cs", qb "componentProperty", eg "p") &&
     (p1_measure.apply [(eg "cs", qb "measure", eg "p")]).contains
        (eg "p", rdfType, qb "MeasureProperty")) = true := by decide +kernel

theorem p1_attribute_test :
    ((p1_attribute.apply [(eg "cs", qb "attribute", eg "p")]).contains
        (eg "cs", qb "componentProperty", eg "p") &&
     (p1_attribute.apply [(eg "cs", qb "attribute", eg "p")]).contains
        (eg "p", rdfType, qb "AttributeProperty")) = true := by decide +kernel

/-! ## Phase 2 on the abbreviated graph `tiny` -/

/-- Dataset attachment: the unit is pushed down to both observations. -/
theorem p2_dataset_attachment :
    ((normalize tiny).contains (eg "o1", eg "unit", eg "Year") &&
     (normalize tiny).contains (eg "o2", eg "unit", eg "Year")) = true := by decide +kernel

/-- Slice attachment / dimension values on slices: the dimension value of the slice is pushed
down to both observations. -/
theorem p2_slice_attachment :
    ((normalize tiny).contains (eg "o1", eg "dim", int 5) &&
     (normalize tiny).contains (eg "o2", eg "dim", int 5)) = true := by decide +kernel

/-- Phase 1 supplies the types: both observations are typed. -/
theorem p1_types_observations :
    ((normalize tiny).contains (eg "o1", rdfType, qb "Observation") &&
     (normalize tiny).contains (eg "o2", rdfType, qb "Observation")) = true := by decide +kernel

/-- The abbreviated graph violates constraints (the instance data is not yet complete and the
`qb:dimension` shortcuts are not expanded), its normalization violates none. -/
theorem tiny_raw_violations : violations dm {} tiny = [3, 8] := by decide +kernel
theorem tiny_normalized_violations : violations dm {} (normalize tiny) = [] := by decide +kernel

/-- Well-formed abbreviated cube, and not a well-formed cube as it stands. -/
theorem tiny_wellFormedAbbreviated : wellFormedAbbreviated dm {} tiny = true := by decide +kernel
theorem tiny_not_wellFormed : wellFormed dm {} tiny = false := by decide +kernel

/-- Normalization is idempotent on `tiny` (it adds nothing the second time). -/
theorem tiny_idempotent : (normalize (normalize tiny)).length = (normalize tiny).length := by
  decide +kernel

/-! ## The examples of the document -/

/-- Example 9 in normalized form is a well-formed cube after Phase 1 (the DSD of Example 4 uses
`qb:dimension`, `qb:measure`, `qb:attribute`). -/
def ex9_ok : Bool := violations dm {} (normalize (ex9 ++ ex4Context)) == []

#guard ex9_ok

/-- Example 10 (abbreviated) normalizes to a graph that contains every triple of Example 9 (the
unit of measure is pushed down to the observations), and is well-formed. -/
def ex10_expands_to_ex9 : Bool :=
  ex9Obs.all (fun t => (normalize (ex10 ++ ex4Context)).contains t) &&
  violations dm {} (normalize (ex10 ++ ex4Context)) == []

#guard ex10_expands_to_ex9

/-- Example 10 as it stands violates IC-3 (the DSD has no `qb:componentProperty` triples before
Phase 1).  This is expected: the example is an abbreviated cube, and section 11 defines "well-formed
abbreviated" for exactly this case (Observation 9, refuted as a defect by the second review). -/
def ex10_raw : Bool := violations dm {} (ex10 ++ ex4Context) == [3]

#guard ex10_raw

/-- Examples 5 and 6 (multi-measure): well-formed after Phase 1. -/
def ex5_6_ok : Bool := violations dm {} (normalize ex5_6) == []

#guard ex5_6_ok

/-- Example 8 verbatim, with the two statements about `qb:measureType` of the vocabulary file,
under the lenient reading of `HAVING`: violates IC-0 (the lexical form `"30-07-2010"` is not an
`xsd:date`) and IC-17 (the two observations are at different points: Observation 6).  Under
SPARQL 1.1 as written only IC-0 fires (`ex8_verbatim_strict`, Observation 11). -/
def ex8_verbatim : Bool := violations dm lenientCfg (normalize (ex8 ++ measureTypeDecl)) == [0, 17]

#guard ex8_verbatim

/-- Example 8 verbatim under SPARQL 1.1 as written: only IC-0. -/
def ex8_verbatim_strict : Bool := violations dm {} (normalize (ex8 ++ measureTypeDecl)) == [0]

#guard ex8_verbatim_strict

/-- Example 8 with the date corrected: well-formed. -/
def ex8_fixed_ok : Bool := violations dm {} (normalize (ex8Fixed ++ measureTypeDecl)) == []

#guard ex8_fixed_ok

/-- Without the vocabulary's `rdfs:range` for `qb:measureType`, IC-4 fails on Example 8 once
Phase 1 has typed `qb:measureType` as a dimension (Observation 10). -/
def ex8_without_vocabulary : Bool := violations dm {} (normalize ex8Fixed) == [4]

#guard ex8_without_vocabulary

/-- Examples 11 and 12 (slices; dimension values repeated on the observations): well-formed. -/
def ex11_12_ok : Bool := violations dm {} (normalize ex11_12) == []

#guard ex11_12_ok

/-- Example 16: the instantiation query of IC-20 returns `spatial:contains`; Example 17: the
instantiation query of IC-21 returns `spatial:within`. -/
theorem ex16_instances : instances {} ex16 ic20Instantiation = [spatial "contains"] := by
  decide +kernel
theorem ex17_instances : instances {} ex17 ic21Instantiation = [spatial "within"] := by
  decide +kernel
theorem ex16_no_ic21_instance : instances {} ex16 ic21Instantiation = [] := by decide +kernel

/-- Example 16 has eleven roots. -/
theorem ex16_eleven_roots : (objs ex16 (eg "GBgeoHierarchy") (qb "hierarchyRoot")).length = 11 := by
  decide +kernel

/-- Example 16 as written has a dimension without `rdfs:range` (IC-4; Observation 15). -/
def ex16_ic4 : Bool := violations dm {} (normalize ex16) == [4]

#guard ex16_ic4

/-! ## The running example (Appendix C) -/

/-- Appendix C has 24 observations in 6 slices. -/
def appendixC_counts : Bool :=
  (instancesOf (normalize runningExample) (qb "Observation")).length == 24 &&
  (instancesOf (normalize runningExample) (qb "Slice")).length == 6

#guard appendixC_counts

/-- The value of `eg:lifeExpectancy` of the observation for an area, period and sex in a graph
(`none` if there is not exactly one). -/
def lifeValue (g : Graph) (area : String) (y : String) (sx : String) : List String :=
  (instancesOf g (qb "Observation")).filterMap (fun o =>
    if (objs g o (eg "refArea")).contains (exGeo area) && (objs g o (eg "refPeriod")).contains (period y) &&
       (objs g o (sdmxDimension "sex")).contains (sdmxCode sx) then
      (objs g o (eg "lifeExpectancy")).head?.map lexOf else none)

/-- After normalization every cell of the table of 5.4 is found with its value (the dimension
values of the slices have been pushed down to the observations): Cardiff 2005 female 83.7,
Merthyr Tydfil 2006 male 74.9, Newport 2004 male 76.7. -/
def table_cells : Bool :=
  lifeValue (normalize runningExample) "cardiff_00pt" "2005" "sex-F" == ["83.7"] &&
  lifeValue (normalize runningExample) "merthyr_tdfil_00ph" "2006" "sex-M" == ["74.9"] &&
  lifeValue (normalize runningExample) "newport_00pr" "2004" "sex-M" == ["76.7"]

#guard table_cells

/-- In the abbreviated graph the period and sex are not on the observations. -/
def abbreviated_has_no_period_on_obs : Bool :=
  lifeValue runningExample "cardiff_00pt" "2005" "sex-F" == []

#guard abbreviated_has_no_period_on_obs

/-- Appendix C as it stands violates IC-3 and IC-8 (no `qb:componentProperty` triples before
Phase 1); its normalization satisfies every constraint, as the Appendix says ("It passes all the
integrity checks"), and it is a well-formed abbreviated cube. -/
def appendixC_raw : Bool := violations dm {} runningExample == [3, 8]

#guard appendixC_raw

def appendixC_normalized : Bool := violations dm {} (normalize runningExample) == []

#guard appendixC_normalized

def appendixC_wellFormed : Bool :=
  wellFormedAbbreviated dm {} runningExample && datatypesCovered dm runningExample

#guard appendixC_wellFormed

/-- Without the declaration of `sdmx-dimension:sex` the Appendix C cube violates IC-4 (the
dimension has no range): "when the declaration of sdmx-dimension:sex is included". -/
def appendixC_needs_sex_declaration : Bool :=
  violations dm {} (normalize (appendixC ++ sexCodeList)) == [4]

#guard appendixC_needs_sex_declaration

/-- Without the definition of the code list IC-19 finds nothing (its patterns need
`?list a skos:ConceptScheme`); with a code list whose concepts are not linked by `skos:inScheme`
it fails.  The document states this precondition itself: the check "must be applied to an RDF
graph which contains the definition of the code list" (Observation 13, not a defect). -/
def appendixC_code_list : Bool :=
  violations dm {} (normalize (appendixC ++ sexDeclaration)) == [] &&
  violations dm {} (normalize (appendixC ++ sexDeclaration ++
    sexCodeList.filter (fun t => t.2.1 != skos "inScheme"))) == [19]

#guard appendixC_code_list

/-- Section 9: of the nine recommended metadata terms Appendix C gives all but
`dct:modified` and `dct:license`. -/
def appendixC_metadata : Bool :=
  missingMetadata appendixC (eg "dataset-le3") == [dct "modified", dct "license"]

#guard appendixC_metadata

end Owl2Verify.SemWeb.Full.DataCube
