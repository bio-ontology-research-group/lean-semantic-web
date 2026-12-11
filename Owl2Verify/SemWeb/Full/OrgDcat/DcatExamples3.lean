import Owl2Verify.SemWeb.Full.OrgDcat.DcatMore
import Owl2Verify.SemWeb.Full.OrgDcat.DcatExData

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.DcatExamples3
  Completion pass (December 2026): the examples of "Data Catalog Vocabulary (DCAT) - Version 3"
  that are fragments of one catalogue (Examples 1-5, 9-12, 45), the examples with geometry literals
  (28-32, 60), and the examples whose resources the text leaves untyped (37, 53, 54, 56).
  Graphs are the literal transcriptions of `DcatExData`; additions are written out.
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Dcat

open Owl2Verify.SemWeb.Full.OrgDcat

/-- Examples 1-5, 10-12 describe one catalogue (`ex:catalog`, `ex:dataset-001` ..): together the
    fragments are clean against the file and the document. -/
def exCatalogue : Graph :=
  dcatEx1 ++ dcatEx2 ++ dcatEx3 ++ dcatEx4 ++ dcatEx5 ++ dcatEx10 ++ dcatEx11 ++ dcatEx12

theorem exCatalogue_clean : checkAll dcatDatatypes dcatCheckOnt exCatalogue = [] := by
  decide +kernel

/-- Examples 9 and 45 (a catalogue record and its primary topic) belong to the same catalogue:
    with the fragments that type their datasets and distributions they are clean. -/
theorem exRecords_clean :
    checkAll dcatDatatypes dcatCheckOnt
      (dcatEx9 ++ dcatEx45 ++ dcatEx1 ++ dcatEx3 ++ dcatEx4 ++ dcatEx10 ++ dcatEx11) = [] := by
  decide +kernel

/-- Example 56: the zip distribution `ex:timescale.zip` is not typed in the example; typed, the
    example is clean. -/
theorem ex56_clean_typed :
    checkAll dcatDatatypes dcatCheckOnt (dcatEx56 ++ [ty "ex:timescale.zip" "dcat:Distribution"]) = [] := by
  decide +kernel

/-- Example 37: the two series `ex:employment`, `ex:finance` are not typed in the example. -/
theorem ex37_clean_typed :
    checkAll dcatDatatypes dcatCheckOnt
      (dcatEx37 ++ [ty "ex:employment" "dcat:DatasetSeries", ty "ex:finance" "dcat:DatasetSeries"]) = [] := by
  decide +kernel

/-- Examples 53 and 54: the role individuals (ISO 19115 role codes, IANA link relations) are not
    typed `dcat:Role`; without the typing the file's range of `dcat:hadRole` reports them. -/
theorem ex53_54_roles_untyped :
    ((checkAll dcatDatatypes dcatCheckOnt (dcatEx53 ++ dcatEx54)).all fun v => v.kind == "range")
    ∧ !(checkAll dcatDatatypes dcatCheckOnt (dcatEx53 ++ dcatEx54)).isEmpty := by
  decide +kernel

/-! ## Geometry examples -/

/-- The ontology for the geometry examples: the file with the range of `locn:geometry` widened to
    the union of `locn:Geometry` and `geosparql:wktLiteral` (6.16.1: "the geometry could be
    encoded by a literal, as WKT"; DCAT 2 erratum 177 on this range). -/
def dcatGeoOnt : Ontology :=
  (dcatCheckOnt.filter fun ax => match ax with
    | .range "locn:geometry" _ => false
    | _ => true) ++ dcatExternalMore.filter fun ax => match ax with
    | .range "locn:geometry" _ => true
    | _ => false

/-- Examples 29 and 30 give `locn:geometry` a WKT literal; with the range as stated in the file
    (`locn:Geometry`) the checker reports exactly that range violation, with the widened range
    the examples are clean. -/
theorem ex29_30_geometry :
    ((checkAll dcatGeoDatatypes dcatCheckOnt dcatEx29).map (·.kind) = ["range"])
    ∧ ((checkAll dcatGeoDatatypes dcatCheckOnt dcatEx30).map (·.kind) = ["range"])
    ∧ checkAll dcatGeoDatatypes dcatGeoOnt dcatEx29 = []
    ∧ checkAll dcatGeoDatatypes dcatGeoOnt dcatEx30 = [] := by
  decide +kernel

/-- Every WKT literal of the geometry examples is accepted by the recogniser (`wktValid`). -/
theorem wkt_examples_valid :
    [dcatEx28, dcatEx29, dcatEx30, dcatEx31, dcatEx32, dcatEx60, dcatEx61].all (fun g =>
      (g.filter fun t => match t.o with
        | .lit _ dt _ => dt == "geosparql:wktLiteral" || dt == "gsp:wktLiteral"
        | _ => false).all fun t => match t.o with
        | .lit l _ _ => wktValid l
        | _ => false) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OrgDcat.Dcat
