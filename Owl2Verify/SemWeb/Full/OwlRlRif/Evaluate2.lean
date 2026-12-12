/-
OWL 2 RL in RIF -- Lean translation, part 8: checks on the output of the template algorithm of
Appendix 8 as a whole, and the Section 4.2 example.

A run of the complete Appendix 7 rule set on a non-trivial graph is beyond what kernel
evaluation handles here (the eq-ref clauses make every term owl:sameAs itself and the eq-rep
clauses then rescan the graph); the comparison of FixedRules ∪ templateRules with Appendix 7 is
therefore made row by row (part 7) and, below, on the non-list rows that a small ontology
triggers.
-/
import Owl2Verify.SemWeb.Full.OwlRlRif.Evaluate

namespace Owl2Verify.SemWeb.Full.OwlRlRif

/-- Section 4.2: the example clause is the Section 4.1/4.2 translation of prp-pdw. -/
theorem sec42_example_is_translation :
    (rowTranslation prp_pdw).all (canonEq toyDt sec42_example) = true := by decide +kernel

/-! ## Template output on an ontology using every pattern -/

def lstU : Term × Graph := mkList 600 [.ex 61, .ex 62]

/-- A graph matching every pattern of the table (each construct once). -/
def gAll : Graph :=
  [(.ex 70, tyT, .v .owl_FunctionalProperty), (.ex 70, tyT, .v .owl_InverseFunctionalProperty),
   (.ex 70, tyT, .v .owl_IrreflexiveProperty), (.ex 70, tyT, .v .owl_SymmetricProperty),
   (.ex 70, tyT, .v .owl_AsymmetricProperty), (.ex 70, tyT, .v .owl_TransitiveProperty),
   (.ex 70, .v .rdfs_subPropertyOf, .ex 71), (.ex 70, .v .owl_equivalentProperty, .ex 71),
   (.ex 70, .v .owl_propertyDisjointWith, .ex 71), (.ex 70, .v .owl_inverseOf, .ex 71),
   (.ex 72, .v .owl_someValuesFrom, .ex 73), (.ex 72, .v .owl_onProperty, .ex 70),
   (.ex 74, .v .owl_allValuesFrom, .ex 73), (.ex 74, .v .owl_onProperty, .ex 70),
   (.ex 75, .v .owl_hasValue, .ex 1), (.ex 75, .v .owl_onProperty, .ex 70),
   (.ex 76, .v .owl_maxCardinality, .lit "1" .nonNegativeInteger), (.ex 76, .v .owl_onProperty, .ex 70),
   (.ex 77, .v .owl_maxQualifiedCardinality, .lit "0" .nonNegativeInteger),
   (.ex 77, .v .owl_onProperty, .ex 70), (.ex 77, .v .owl_onClass, .ex 73),
   (.b 3, tyT, .v .owl_AllDifferent), (.b 3, .v .owl_members, lstU.1),
   (.ex 78, .v .owl_propertyChainAxiom, lstU.1), (.ex 79, .v .owl_hasKey, lstU.1),
   (.ex 80, .v .owl_intersectionOf, lstU.1), (.ex 81, .v .owl_unionOf, lstU.1),
   (.ex 82, .v .owl_oneOf, lstU.1), (.ex 83, .v .owl_disjointWith, .ex 84),
   (.ex 83, .v .owl_complementOf, .ex 85)] ++ lstU.2

/-- Every clause the template algorithm emits for `gAll` (with $i$ from 0) is well formed and
safe; the pattern constants 1 and 0 match the literals "1"/"0"^^xsd:nonNegativeInteger by data
value. -/
theorem template_output_ok :
    let out := templateRules toyDt 0 templateTable gAll
    out.all Rule.wellFormed = true ∧ out.all Rule.safe = true ∧
      out.any (fun r => r.label == some "cls-maxc2") = true ∧
      out.any (fun r => r.label == some "cls-maxqc1") = true := by decide +kernel

/-! ## Appendix 7 versus templateRules on a small ontology (non-list rows) -/

/-- A small ontology without lists: a symmetric, transitive property, an existential and a
universal restriction, a sub-property. -/
def gSmall : Graph :=
  [(.ex 70, tyT, .v .owl_SymmetricProperty), (.ex 70, tyT, .v .owl_TransitiveProperty),
   (.ex 72, .v .owl_someValuesFrom, .ex 73), (.ex 72, .v .owl_onProperty, .ex 70),
   (.ex 74, .v .owl_allValuesFrom, .ex 73), (.ex 74, .v .owl_onProperty, .ex 71),
   (.ex 70, .v .rdfs_subPropertyOf, .ex 71),
   (.ex 1, .ex 70, .ex 2), (.ex 2, .ex 70, .ex 3), (.ex 3, tyT, .ex 73), (.ex 1, tyT, .ex 74)]

/-- The Appendix 7 clauses for the rows this ontology triggers. -/
def smallFixed : List Rule := [r_prp_symp, r_prp_trp, r_cls_svf1, r_cls_avf, r_prp_spo1]

/-- The closure under these Appendix 7 clauses and under the clauses the template algorithm
emits for the ontology are the same set of triples (fuel 4 rounds, enough here: one more round
adds nothing in either). -/
theorem cmp_fixed_vs_template_small :
    let a := (rRun .intended smallFixed 4 gSmall).tr
    let t := (tRun templateTable 0 [] 4 gSmall).tr
    a.all (hasT t) = true ∧ t.all (hasT a) = true ∧
      (rRun .intended smallFixed 5 gSmall).tr.length = a.length ∧
      (tRun templateTable 0 [] 5 gSmall).tr.length = t.length ∧
      hasT a (.ex 1, .ex 70, .ex 3) = true ∧ hasT a (.ex 3, .ex 70, .ex 1) = true ∧
      hasT a (.ex 2, tyT, .ex 72) = true ∧ hasT a (.ex 2, tyT, .ex 73) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlRlRif
