import LeanSemanticWeb.Specs.Odrl.Xml

/-!
  LeanSemanticWeb.Specs.Odrl.DefectProofs

  Lean statements of audit defects NAP-33 and NAP-36 (ODRL Information Model and Vocabulary), listed
  under the Web Annotation batch module in the audit but about the ODRL specifications.
-/

namespace LeanSemanticWeb.Specs.Odrl.DefectProofs
open LeanSemanticWeb.Specs.Odrl LeanSemanticWeb.Specs.Odrl.Examples

/-- NAP-33, ODRL VOC 3.2.1 note vs IM 2.1 and IM Examples 20, 21: Examples 20 and 21 are Agreement
policies with only an obligation (no permission, no prohibition); the only MUST they violate is the
requirement of the Vocabulary note ("An Agreement Policy MUST contain at least one Permission or
Prohibition rule"), a non-normative requirement, so they conform to the normative text of the
Information Model, which allows an obligation as the one rule. -/
theorem nap_33_agreement_note_vs_obligation :
    ex20.permission = [] ∧ ex20.prohibition = [] ∧ ex20.obligation.length = 1 ∧
    ex21.permission = [] ∧ ex21.prohibition = [] ∧ ex21.obligation.length = 1 ∧
    ex20.mustViolations exCfg [] = [Req.typeNeedsPermOrProh] ∧
    ex21.mustViolations exCfg [] = [Req.typeNeedsPermOrProh] ∧
    Req.typeNeedsPermOrProh.normative = false ∧
    ex20.normativeValidB exCfg [] = true ∧ ex21.normativeValidB exCfg [] = true := by
  decide +kernel

/-- A `constraint` element with both `rightOperand` and `rightOperandReference`, as VOC 5.3 "rightOperand
and/or rightOperandReference (REQUIRED)" allows. Helper of this file. -/
def bothOperandsXml : XNode :=
  .elem "constraint" [("name", "odrl:dateTime"), ("operator", "odrl:lt"),
    ("rightOperand", "2018-01-01"), ("rightOperandReference", "http://example.com/limit")] []

/-- NAP-36, IM 2.5.1 vs VOC 5.3: a constraint element with both right-operand attributes satisfies the
attribute sets transcribed from VOC 5.3 ("and/or"), but the Constraint it denotes violates IM 2.5.1
("Only one of rightOperand or rightOperandReference MUST appear"). -/
theorem nap_36_only_one_vs_and_or :
    bothOperandsXml.attrSetOk = true ∧
    (Constraint.violations exCfg exVocab [] "c" (xmlConstraint "" bothOperandsXml)).contains
      ⟨.constraintRightBoth, "c"⟩ = true := by
  decide +kernel

end LeanSemanticWeb.Specs.Odrl.DefectProofs
