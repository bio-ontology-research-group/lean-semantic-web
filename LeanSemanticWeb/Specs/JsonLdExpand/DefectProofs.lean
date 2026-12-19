import LeanSemanticWeb.Specs.JsonLdExpand.TestsMore

/-!
# JSON-LD syntax grammar (§9): defect statements (batch d7)

NJLDF-33 and NJLDF-34 (audit entries filed under module JsonLdFraming, but they are about the
Syntax §9 grammar transcribed in `JsonLdExpand/Grammar.lean`, so they live here).
-/

namespace LeanSemanticWeb.Specs.JsonLdExpand.DefectProofs

open LeanSemanticWeb.Specs.JsonLdExpand LeanSemanticWeb.Specs.JsonLdExpand.Tests

/-- A document: an array with one node object using the term `label`. -/
def docLabel : JValue := ja [jo [("label", ji 3)]]

/-- The initial active context over the test base. -/
def acInit : ActiveContext := ActiveContext.initial (some "http://base.example/")

/-- The active context after processing a context that gives `label` an `@language` container. -/
def acLabel : ActiveContext :=
  match pc testEnv
      (jo [("label", jo [("@id", js "http://x/label"), ("@container", js "@language")])]) with
  | .ok ac => ac
  | .error _ => acInit

/-- NJLDF-33 (Syntax §9): the grammar's conditions are relative to "the active context", which §9
never defines; the module takes it as a parameter `ac0` (and follows the Expansion Algorithm
inside the document). The same document is well formed in one active context and ill formed in
another, so the grammar by itself does not determine which documents are well formed. (The
document and both contexts are concrete; the choice of contexts is HELPER.) -/
theorem njldf_33_active_context_undefined :
    wfDocumentIn fuel gp acInit docLabel = true ∧
    wfDocumentIn fuel gp acLabel docLabel = false := by
  decide +kernel

/-- Id-map document: term `byId` with container `@id`, entry key `k` whose node has `@id` `v`. -/
def docId (k v : String) : JValue :=
  jo [("@context", jo [("byId", jo [("@id", js "http://x/byId"), ("@container", js "@id")])]),
      ("byId", jo [(k, jo [("@id", js v)])])]

/-- The grammar environment of the initial context. -/
def gInit : GrammarEnv := gpStd.view acInit

/-- NJLDF-34 (Syntax §9.11 and §9.12): (1) "its value MUST be equivalent to the referencing key"
is undefined: the key `http://base.example/a` and the `@id` `a` are different strings, yet the
module (reading "equivalent" as "equal after document-relative IRI expansion") accepts the id map;
an `@id` expanding differently is rejected. (2) "strings which expand to node objects" is
undefined: in a type map the same string value is rejected or accepted depending on whether the
term has a type mapping `@id` (the module's reading of Value Expansion); the grammar itself says
nothing. -/
theorem njldf_34_equivalent_and_expand :
    ("a" ≠ "http://base.example/a") ∧
    wfDocument fuel gpStd (docId "http://base.example/a" "a") = true ∧
    wfDocument fuel gpStd (docId "http://base.example/a" "b") = false ∧
    wfTypeMap 5 gpStd acInit gInit "byT" [("http://x/T", js "http://x/n")] = false ∧
    wfTypeMap 5 gpStd acInit { gInit with typeMappingOf := fun _ => some "@id" } "byT"
      [("http://x/T", js "http://x/n")] = true := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end LeanSemanticWeb.Specs.JsonLdExpand.DefectProofs
