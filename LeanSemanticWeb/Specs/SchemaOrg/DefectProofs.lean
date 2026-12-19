import LeanSemanticWeb.Specs.SchemaOrg

/-!
  Defect statements for the Schema.org module (batch d14).
  The page headings are transcribed here from the saved term pages (`infotype` line of each
  page); they are not part of the module's earlier transcription.
-/

namespace LeanSemanticWeb.Specs.SchemaOrg.DefectProofs
open LeanSemanticWeb.Specs.SchemaOrg

/-- The `infotype` line printed at the top of the term page of a term (saved pages
    `terms/<Term>.html`): "A Schema.org Data Type" or "A Schema.org Type".  Transcribed for the
    terms below only. -/
def pageHeading : Term → Option String
  | .DataType => some "A Schema.org Data Type"
  | .Boolean => some "A Schema.org Data Type"
  | .Text => some "A Schema.org Data Type"
  | .Number => some "A Schema.org Data Type"
  | .Date => some "A Schema.org Data Type"
  | .URL => some "A Schema.org Type"
  | _ => none

/-- SCHEMA-ORG-O4, Boolean term page: `schema:Boolean` is a data type (not an `Enumeration`),
    yet it has the enumerated members `schema:True` and `schema:False` (existing
    `boolean_members`); it shows that members are attached to a class that the vocabulary does
    not make an Enumeration. -/
theorem schema_org_o4_boolean_members_without_enumeration :
    (frag.members.filter (·.2 == .t .Boolean)).map (·.1) = [.t .True, .t .False] ∧
    frag.isSubTypeOf (.t .Boolean) (.t .Enumeration) = false ∧
    frag.dataTypes.contains (.t .Boolean) = true := by
  decide +kernel

/-- SCHEMA-ORG-O4, Boolean term page: no lexical form is given, and the transcription had to
    choose; the member name `True` and the JSON/XSD form `true` are both accepted, so the text
    does not decide between them (the checker's choice is the module's, not the text's). -/
theorem schema_org_o4_no_lexical_form_in_text :
    DT.isBooleanLex "True" = true ∧ DT.isBooleanLex "true" = true ∧
    DT.isBooleanLex "1" = false := by
  decide +kernel

/-- SCHEMA-ORG-O11, term pages: URL is below Text, which is a DataType (hierarchy of the
    fragment), so URL is a data type; the transcribed headings: Text's page says "Data Type",
    URL's says "Type".  Shows the two headings disagree for a class and its super-class. -/
theorem schema_org_o11_url_heading :
    frag.isSubTypeOf (.t .URL) (.t .Text) = true ∧
    frag.dataTypes.contains (.t .Text) = true ∧
    pageHeading .Text = some "A Schema.org Data Type" ∧
    pageHeading .URL = some "A Schema.org Type" ∧
    pageHeading .Text ≠ pageHeading .URL := by
  decide +kernel

end LeanSemanticWeb.Specs.SchemaOrg.DefectProofs
