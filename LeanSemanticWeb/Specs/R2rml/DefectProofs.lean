import LeanSemanticWeb.Specs.R2rml

/-!
  Defect statements for the R2RML module (batch d14).
-/

namespace LeanSemanticWeb.Specs.R2rml.DefectProofs
open LeanSemanticWeb.Specs.R2rml

/-- Second reading of "column-based term map" (7.4): a term map that refers to some column
    (non-empty set of referenced columns, 7.1-7.3), so that a template-valued term map with a
    column reference is column-based too.  Own helper; the module reads the phrase as
    "column-valued" (`TermMap.isColumn`). -/
def isColumnBased (tm : TermMap) : Bool := !tm.referencedColumns.isEmpty

/-- Term type of an object map without `rr:termType` under reading 2 (7.4 rule: Literal if
    column-based, or a language or datatype is present; IRI otherwise).  Own helper. -/
def termTypeReading2 (tm : TermMap) : TermType :=
  if isColumnBased tm ∨ tm.language.isSome ∨ tm.datatype.isSome then .Literal else .IRI

/-- A template-valued object map `{name}` with a column reference and no further properties. -/
def tmTemplate : TermMap := { value := .template "http://example.com/{name}" }

/-- NRDB-O7, 7.4: the rule says "column-based term map", while the defined term is
    "column-valued term map" (7.2).  The two readings differ on a template-valued object map
    that references a column: under "column-valued" (the module) its term type is `rr:IRI`, under
    "refers to a column" it is `rr:Literal`. -/
theorem nrdb_o7_column_based_vs_column_valued :
    tmTemplate.isColumn = false ∧ isColumnBased tmTemplate = true ∧
    tmTemplate.hasTermType .object .IRI = true ∧ termTypeReading2 tmTemplate = .Literal := by
  decide +kernel

end LeanSemanticWeb.Specs.R2rml.DefectProofs
