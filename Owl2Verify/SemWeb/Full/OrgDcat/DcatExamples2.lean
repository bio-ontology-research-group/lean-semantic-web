import Owl2Verify.SemWeb.Full.OrgDcat.DcatMore
import Owl2Verify.SemWeb.Full.OrgDcat.DcatExData

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.DcatExamples2
  Completion pass (December 2026): checks of the examples of "Data Catalog Vocabulary (DCAT) -
  Version 3" transcribed literally by `DcatExData` (every Turtle example of the document except
  the table of Example 46).  Each example has its size theorem; examples that are consistent with
  the file by themselves have a `checkAll` theorem against the file and the statements of the
  document (`dcatCheckOnt`); the examples that are fragments with untyped neighbours are combined
  with the fragments they refer to.
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Dcat

open Owl2Verify.SemWeb.Full.OrgDcat

theorem dcatEx_sizes :
    [dcatEx1.length == 11,
     dcatEx2.length == 3,
     dcatEx3.length == 24,
     dcatEx4.length == 6,
     dcatEx5.length == 4,
     dcatEx6.length == 3,
     dcatEx7.length == 4,
     dcatEx8.length == 11,
     dcatEx9.length == 4,
     dcatEx10.length == 6,
     dcatEx11.length == 6,
     dcatEx12.length == 24,
     dcatEx13.length == 2,
     dcatEx14.length == 2,
     dcatEx15.length == 16,
     dcatEx16.length == 2,
     dcatEx17.length == 6,
     dcatEx18.length == 2,
     dcatEx19.length == 8,
     dcatEx20.length == 18,
     dcatEx21.length == 3,
     dcatEx22.length == 3,
     dcatEx23.length == 5,
     dcatEx24.length == 10,
     dcatEx25.length == 10,
     dcatEx26.length == 16,
     dcatEx27.length == 4,
     dcatEx28.length == 6,
     dcatEx29.length == 4,
     dcatEx30.length == 4,
     dcatEx31.length == 4,
     dcatEx32.length == 9,
     dcatEx33.length == 13,
     dcatEx34.length == 10,
     dcatEx35.length == 5,
     dcatEx36.length == 11,
     dcatEx37.length == 16,
     dcatEx38.length == 20,
     dcatEx39.length == 34,
     dcatEx40.length == 49,
     dcatEx41.length == 13,
     dcatEx42.length == 21,
     dcatEx43.length == 5,
     dcatEx44.length == 2,
     dcatEx45.length == 5,
     dcatEx47.length == 13,
     dcatEx48.length == 10,
     dcatEx49.length == 6,
     dcatEx50.length == 27,
     dcatEx51.length == 11,
     dcatEx52.length == 15,
     dcatEx53.length == 9,
     dcatEx54.length == 10,
     dcatEx55.length == 10,
     dcatEx56.length == 26,
     dcatEx57.length == 79,
     dcatEx58.length == 12,
     dcatEx59.length == 7,
     dcatEx60.length == 17,
     dcatEx61.length == 43,
     dcatEx62.length == 7,
     dcatEx63.length == 7,
     dcatEx64.length == 8,
     dcatEx52Block.length == 3,
     dcatEx52Tail.length == 4].all id = true := by
  decide +kernel

theorem dcatEx2_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx2 = [] := by
  decide +kernel

theorem dcatEx4_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx4 = [] := by
  decide +kernel

theorem dcatEx6_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx6 = [] := by
  decide +kernel

theorem dcatEx7_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx7 = [] := by
  decide +kernel

theorem dcatEx8_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx8 = [] := by
  decide +kernel

theorem dcatEx10_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx10 = [] := by
  decide +kernel

theorem dcatEx11_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx11 = [] := by
  decide +kernel

theorem dcatEx13_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx13 = [] := by
  decide +kernel

theorem dcatEx14_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx14 = [] := by
  decide +kernel

theorem dcatEx15_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx15 = [] := by
  decide +kernel

theorem dcatEx16_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx16 = [] := by
  decide +kernel

theorem dcatEx17_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx17 = [] := by
  decide +kernel

theorem dcatEx18_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx18 = [] := by
  decide +kernel

theorem dcatEx19_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx19 = [] := by
  decide +kernel

theorem dcatEx20_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx20 = [] := by
  decide +kernel

theorem dcatEx21_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx21 = [] := by
  decide +kernel

theorem dcatEx22_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx22 = [] := by
  decide +kernel

theorem dcatEx23_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx23 = [] := by
  decide +kernel

theorem dcatEx24_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx24 = [] := by
  decide +kernel

theorem dcatEx25_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx25 = [] := by
  decide +kernel

theorem dcatEx26_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx26 = [] := by
  decide +kernel

theorem dcatEx27_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx27 = [] := by
  decide +kernel

theorem dcatEx28_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx28 = [] := by
  decide +kernel

theorem dcatEx31_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx31 = [] := by
  decide +kernel

theorem dcatEx32_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx32 = [] := by
  decide +kernel

theorem dcatEx33_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx33 = [] := by
  decide +kernel

theorem dcatEx34_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx34 = [] := by
  decide +kernel

theorem dcatEx35_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx35 = [] := by
  decide +kernel

theorem dcatEx36_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx36 = [] := by
  decide +kernel

theorem dcatEx38_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx38 = [] := by
  decide +kernel

theorem dcatEx39_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx39 = [] := by
  decide +kernel

theorem dcatEx40_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx40 = [] := by
  decide +kernel

theorem dcatEx41_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx41 = [] := by
  decide +kernel

theorem dcatEx42_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx42 = [] := by
  decide +kernel

theorem dcatEx43_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx43 = [] := by
  decide +kernel

theorem dcatEx44_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx44 = [] := by
  decide +kernel

theorem dcatEx47_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx47 = [] := by
  decide +kernel

theorem dcatEx48_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx48 = [] := by
  decide +kernel

theorem dcatEx49_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx49 = [] := by
  decide +kernel

theorem dcatEx50_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx50 = [] := by
  decide +kernel

theorem dcatEx51_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx51 = [] := by
  decide +kernel

theorem dcatEx52_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx52 = [] := by
  decide +kernel

theorem dcatEx55_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx55 = [] := by
  decide +kernel

theorem dcatEx57_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx57 = [] := by
  decide +kernel

theorem dcatEx58_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx58 = [] := by
  decide +kernel

theorem dcatEx59_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx59 = [] := by
  decide +kernel

theorem dcatEx60_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx60 = [] := by
  decide +kernel

theorem dcatEx61_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx61 = [] := by
  decide +kernel

theorem dcatEx62_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx62 = [] := by
  decide +kernel

theorem dcatEx63_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx63 = [] := by
  decide +kernel

theorem dcatEx64_clean : checkAll dcatDatatypes dcatCheckOnt dcatEx64 = [] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OrgDcat.Dcat
