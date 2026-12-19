import LeanSemanticWeb.Specs.VoidDqv

/-!
  Defect statements for the VoID / DQV / DUV / vCard module (batch d9).

  * VOID-DQV-X2: the VoID index description names `void:Datset`, a term the file does not
    declare.  The other batch entries (O4, O24, O29, O32, X1) are covered by existing theorems.
-/

namespace LeanSemanticWeb.Specs.VoidDqv.DefectProofs

open LeanSemanticWeb.Specs.VoidDqv

/-- Helper (defined here): `needle` occurs in `s`. -/
def occursL (n : List Char) : List Char → Bool
  | [] => n.isEmpty
  | h :: t => n.isPrefixOf (h :: t) || occursL n t

def occurs (needle s : String) : Bool := occursL needle.toList s.toList

/-- VOID-DQV-X2 (VoID section 8, index): the index descriptions of `void:feature` and
`void:uriSpace` mention `void:Datset`; no such term is declared by the VoID file (4 classes,
27 properties) or listed in the index, so the descriptions refer to a misspelling of
`void:Dataset`. -/
theorem void_dqv_x2_datset_typo :
    ((Void.indexRows.filter fun r => occurs "void:Datset" r.2.1).map (·.1)) =
      ["void:feature", "void:uriSpace"] ∧
    (Void.voidFile.classes.contains "void:Datset" || Void.voidFile.props.contains "void:Datset" ||
      (Void.indexRows.map (·.1)).contains "void:Datset") = false ∧
    Void.voidFile.classes.contains "void:Dataset" = true := by
  decide +kernel

end LeanSemanticWeb.Specs.VoidDqv.DefectProofs
