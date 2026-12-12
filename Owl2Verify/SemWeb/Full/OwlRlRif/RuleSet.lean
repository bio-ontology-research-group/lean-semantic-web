/-
OWL 2 RL in RIF -- Lean translation, part 4: the rules of Section 4 (analysis) and of
Appendix 7 ("OWL 2 RL ruleset - presentation syntax"), transcribed as data in document order
from the saved copy of https://www.w3.org/TR/rif-owl-rl/ (W3C Working Group Note 5 February 2013).

Every clause is a `Rule` (part 3). The comment label (* <#name> *) is kept in `label`; the helper
clauses for _checkChain, _sameKey and _allTypes carry no label in the document and none here.
Numeric constants written 0 and 1 in the presentation syntax (cls-maxc1/2, cls-maxqc1-4) are the
RIF shortcuts for "0"^^xs:integer and "1"^^xs:integer.
Appendix 9 (XML syntax) repeats Appendix 7 in another concrete syntax: not transcribed (marked
omitted in the coverage file).
-/
import Owl2Verify.SemWeb.Full.OwlRlRif.Rif

namespace Owl2Verify.SemWeb.Full.OwlRlRif

/-! ## Constants -/

/-- rdf:type -/
abbrev kty : Arg := k .rdf_type
/-- owl:sameAs -/
abbrev ksa : Arg := k .owl_sameAs
/-- rdfs:subClassOf -/
abbrev ksco : Arg := k .rdfs_subClassOf
/-- rdfs:subPropertyOf -/
abbrev kspo : Arg := k .rdfs_subPropertyOf
/-- the integer 0 (presentation syntax `0`) -/
abbrev int0 : Arg := .const (.lit "0" .integer)
/-- the integer 1 (presentation syntax `1`) -/
abbrev int1 : Arg := .const (.lit "1" .integer)

/-! ## Appendix 7, "Simple triple rules" (document 1 of 3) -/

def r_eq_ref := rule "eq-ref" ["p", "o", "s"] (fr (q "s") ksa (q "s")) [fr (q "s") (q "p") (q "o")]
def r_eq_ref1 := rule "eq-ref1" ["p", "o", "s"] (fr (q "p") ksa (q "p")) [fr (q "s") (q "p") (q "o")]
def r_eq_ref2 := rule "eq-ref2" ["p", "o", "s"] (fr (q "o") ksa (q "o")) [fr (q "s") (q "p") (q "o")]
def r_eq_sym := rule "eq-sym" ["x", "y"] (fr (q "y") ksa (q "x")) [fr (q "x") ksa (q "y")]
def r_eq_trans := rule "eq-trans" ["x", "z", "y"] (fr (q "x") ksa (q "z"))
  [fr (q "x") ksa (q "y"), fr (q "y") ksa (q "z")]
def r_eq_rep_s := rule "eq-rep-s" ["p", "o", "s", "s2"] (fr (q "s2") (q "p") (q "o"))
  [fr (q "s") ksa (q "s2"), fr (q "s") (q "p") (q "o")]
def r_eq_rep_p := rule "eq-rep-p" ["p", "o", "s", "p2"] (fr (q "s") (q "p2") (q "o"))
  [fr (q "p") ksa (q "p2"), fr (q "s") (q "p") (q "o")]
def r_eq_rep_o := rule "eq-rep-o" ["p", "o", "s", "o2"] (fr (q "s") (q "p") (q "o2"))
  [fr (q "o") ksa (q "o2"), fr (q "s") (q "p") (q "o")]
def r_eq_diff1 := rule "eq-diff1" ["x", "y"] err
  [fr (q "x") ksa (q "y"), fr (q "x") (k .owl_differentFrom) (q "y")]
def r_prp_ap_label := fact "prp-ap-label" (fr (k .rdfs_label) kty (k .owl_AnnotationProperty))
def r_prp_ap_comment := fact "prp-ap-comment" (fr (k .rdfs_comment) kty (k .owl_AnnotationProperty))
def r_prp_ap_seeAlso := fact "prp-ap-seeAlso" (fr (k .rdfs_seeAlso) kty (k .owl_AnnotationProperty))
def r_prp_ap_isDefinedBy :=
  fact "prp-ap-isDefinedBy" (fr (k .rdfs_isDefinedBy) kty (k .owl_AnnotationProperty))
def r_prp_ap_deprecated :=
  fact "prp-ap-deprecated" (fr (k .owl_deprecated) kty (k .owl_AnnotationProperty))
def r_prp_ap_priorVersion :=
  fact "prp-ap-priorVersion" (fr (k .owl_priorVersion) kty (k .owl_AnnotationProperty))
def r_prp_ap_backwardCompatibleWith := fact "prp-ap-backwardCompatibleWith"
  (fr (k .owl_backwardCompatibleWith) kty (k .owl_AnnotationProperty))
def r_prp_ap_incompatibleWith := fact "prp-ap-incompatibleWith"
  (fr (k .owl_incompatibleWith) kty (k .owl_AnnotationProperty))
def r_prp_dom := rule "prp-dom" ["p", "c", "x", "y"] (fr (q "x") kty (q "c"))
  [fr (q "p") (k .rdfs_domain) (q "c"), fr (q "x") (q "p") (q "y")]
def r_prp_rng := rule "prp-rng" ["p", "c", "x", "y"] (fr (q "y") kty (q "c"))
  [fr (q "p") (k .rdfs_range) (q "c"), fr (q "x") (q "p") (q "y")]
def r_prp_fp := rule "prp-fp" ["p", "y2", "x", "y1"] (fr (q "y1") ksa (q "y2"))
  [fr (q "p") kty (k .owl_FunctionalProperty), fr (q "x") (q "p") (q "y1"), fr (q "x") (q "p") (q "y2")]
def r_prp_ifp := rule "prp-ifp" ["p", "x1", "x2", "y"] (fr (q "x1") ksa (q "x2"))
  [fr (q "p") kty (k .owl_InverseFunctionalProperty), fr (q "x1") (q "p") (q "y"),
   fr (q "x2") (q "p") (q "y")]
def r_prp_irp := rule "prp-irp" ["p", "x"] err
  [fr (q "p") kty (k .owl_IrreflexiveProperty), fr (q "x") (q "p") (q "x")]
def r_prp_symp := rule "prp-symp" ["p", "x", "y"] (fr (q "y") (q "p") (q "x"))
  [fr (q "p") kty (k .owl_SymmetricProperty), fr (q "x") (q "p") (q "y")]
def r_prp_asyp := rule "prp-asyp" ["p", "x", "y"] err
  [fr (q "p") kty (k .owl_AsymmetricProperty), fr (q "x") (q "p") (q "y"), fr (q "y") (q "p") (q "x")]
def r_prp_trp := rule "prp-trp" ["p", "x", "z", "y"] (fr (q "x") (q "p") (q "z"))
  [fr (q "p") kty (k .owl_TransitiveProperty), fr (q "x") (q "p") (q "y"), fr (q "y") (q "p") (q "z")]
def r_prp_spo1 := rule "prp-spo1" ["x", "y", "p2", "p1"] (fr (q "x") (q "p2") (q "y"))
  [fr (q "p1") kspo (q "p2"), fr (q "x") (q "p1") (q "y")]
def r_prp_eqp1 := rule "prp-eqp1" ["x", "y", "p2", "p1"] (fr (q "x") (q "p2") (q "y"))
  [fr (q "p1") (k .owl_equivalentProperty) (q "p2"), fr (q "x") (q "p1") (q "y")]
def r_prp_eqp2 := rule "prp-eqp2" ["x", "y", "p2", "p1"] (fr (q "x") (q "p1") (q "y"))
  [fr (q "p1") (k .owl_equivalentProperty) (q "p2"), fr (q "x") (q "p2") (q "y")]
def r_prp_pdw := rule "prp-pdw" ["x", "y", "p2", "p1"] err
  [fr (q "p1") (k .owl_propertyDisjointWith) (q "p2"), fr (q "x") (q "p1") (q "y"),
   fr (q "x") (q "p2") (q "y")]
def r_prp_inv1 := rule "prp-inv1" ["x", "y", "p2", "p1"] (fr (q "y") (q "p2") (q "x"))
  [fr (q "p1") (k .owl_inverseOf) (q "p2"), fr (q "x") (q "p1") (q "y")]
def r_prp_inv2 := rule "prp-inv2" ["x", "y", "p2", "p1"] (fr (q "y") (q "p1") (q "x"))
  [fr (q "p1") (k .owl_inverseOf) (q "p2"), fr (q "x") (q "p2") (q "y")]
def r_cls_thing := fact "cls-thing" (fr (k .owl_Thing) kty (k .owl_Class))
def r_cls_nothing1 := fact "cls-nothing1" (fr (k .owl_Nothing) kty (k .owl_Class))
def r_cls_nothing2 := rule "cls-nothing2" ["x"] err [fr (q "x") kty (k .owl_Nothing)]
def r_cls_svf1 := rule "cls-svf1" ["p", "v", "u", "x", "y"] (fr (q "u") kty (q "x"))
  [fr (q "x") (k .owl_someValuesFrom) (q "y"), fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "u") (q "p") (q "v"), fr (q "v") kty (q "y")]
def r_cls_svf2 := rule "cls-svf2" ["p", "v", "u", "x"] (fr (q "u") kty (q "x"))
  [fr (q "x") (k .owl_someValuesFrom) (k .owl_Thing), fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "u") (q "p") (q "v")]
def r_cls_avf := rule "cls-avf" ["p", "v", "u", "x", "y"] (fr (q "v") kty (q "y"))
  [fr (q "x") (k .owl_allValuesFrom) (q "y"), fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "u") kty (q "x"), fr (q "u") (q "p") (q "v")]
def r_cls_hv1 := rule "cls-hv1" ["p", "u", "x", "y"] (fr (q "u") (q "p") (q "y"))
  [fr (q "x") (k .owl_hasValue) (q "y"), fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "u") kty (q "x")]
def r_cls_hv2 := rule "cls-hv2" ["p", "u", "x", "y"] (fr (q "u") kty (q "x"))
  [fr (q "x") (k .owl_hasValue) (q "y"), fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "u") (q "p") (q "y")]
def r_cls_maxc1 := rule "cls-maxc1" ["p", "u", "x", "y"] err
  [fr (q "x") (k .owl_maxCardinality) int0, fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "u") kty (q "x"), fr (q "u") (q "p") (q "y")]
def r_cls_maxc2 := rule "cls-maxc2" ["p", "y2", "u", "x", "y1"] (fr (q "y1") ksa (q "y2"))
  [fr (q "x") (k .owl_maxCardinality) int1, fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "u") kty (q "x"), fr (q "u") (q "p") (q "y1"), fr (q "u") (q "p") (q "y2")]
def r_cls_maxqc1 := rule "cls-maxqc1" ["p", "c", "u", "x", "y"] err
  [fr (q "x") (k .owl_maxQualifiedCardinality) int0, fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "x") (k .owl_onClass) (q "c"), fr (q "u") kty (q "x"), fr (q "u") (q "p") (q "y"),
   fr (q "y") kty (q "c")]
def r_cls_maxqc2 := rule "cls-maxqc2" ["p", "u", "x", "y"] err
  [fr (q "x") (k .owl_maxQualifiedCardinality) int0, fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "x") (k .owl_onClass) (k .owl_Thing), fr (q "u") kty (q "x"), fr (q "u") (q "p") (q "y")]
def r_cls_maxqc3 := rule "cls-maxqc3" ["p", "y2", "c", "u", "x", "y1"] (fr (q "y1") ksa (q "y2"))
  [fr (q "x") (k .owl_maxQualifiedCardinality) int1, fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "x") (k .owl_onClass) (q "c"), fr (q "u") kty (q "x"), fr (q "u") (q "p") (q "y1"),
   fr (q "y1") kty (q "c"), fr (q "u") (q "p") (q "y2"), fr (q "y2") kty (q "c")]
def r_cls_maxqc4 := rule "cls-maxqc4" ["p", "y2", "u", "x", "y1"] (fr (q "y1") ksa (q "y2"))
  [fr (q "x") (k .owl_maxQualifiedCardinality) int1, fr (q "x") (k .owl_onProperty) (q "p"),
   fr (q "x") (k .owl_onClass) (k .owl_Thing), fr (q "u") kty (q "x"), fr (q "u") (q "p") (q "y1"),
   fr (q "u") (q "p") (q "y2")]
def r_cax_sco := rule "cax-sco" ["x", "c1", "c2"] (fr (q "x") kty (q "c2"))
  [fr (q "c1") ksco (q "c2"), fr (q "x") kty (q "c1")]
def r_cax_eqc1 := rule "cax-eqc1" ["x", "c1", "c2"] (fr (q "x") kty (q "c2"))
  [fr (q "c1") (k .owl_equivalentClass) (q "c2"), fr (q "x") kty (q "c1")]
def r_cax_eqc2 := rule "cax-eqc2" ["x", "c1", "c2"] (fr (q "x") kty (q "c1"))
  [fr (q "c1") (k .owl_equivalentClass) (q "c2"), fr (q "x") kty (q "c2")]
def r_cax_dw := rule "cax-dw" ["x", "c1", "c2"] err
  [fr (q "c1") (k .owl_disjointWith) (q "c2"), fr (q "x") kty (q "c1"), fr (q "x") kty (q "c2")]
def r_scm_cls := rule "scm-cls" ["c"] (fr (q "c") ksco (q "c")) [fr (q "c") kty (k .owl_Class)]
def r_scm_cls1 := rule "scm-cls1" ["c"] (fr (q "c") (k .owl_equivalentClass) (q "c"))
  [fr (q "c") kty (k .owl_Class)]
def r_scm_cls2 := rule "scm-cls2" ["c"] (fr (q "c") ksco (k .owl_Thing)) [fr (q "c") kty (k .owl_Class)]
def r_scm_cls3 := rule "scm-cls3" ["c"] (fr (k .owl_Nothing) ksco (q "c")) [fr (q "c") kty (k .owl_Class)]
def r_scm_sco := rule "scm-sco" ["c1", "c2", "c3"] (fr (q "c1") ksco (q "c3"))
  [fr (q "c1") ksco (q "c2"), fr (q "c2") ksco (q "c3")]
def r_scm_eqc1 := rule "scm-eqc1" ["c1", "c2"] (fr (q "c1") ksco (q "c2"))
  [fr (q "c1") (k .owl_equivalentClass) (q "c2")]
def r_scm_eqc11 := rule "scm-eqc11" ["c1", "c2"] (fr (q "c2") ksco (q "c1"))
  [fr (q "c1") (k .owl_equivalentClass) (q "c2")]
def r_scm_eqc2 := rule "scm-eqc2" ["c1", "c2"] (fr (q "c1") (k .owl_equivalentClass) (q "c2"))
  [fr (q "c1") ksco (q "c2"), fr (q "c2") ksco (q "c1")]
def r_scm_op := rule "scm-op" ["p"] (fr (q "p") kspo (q "p")) [fr (q "p") kty (k .owl_ObjectProperty)]
def r_scm_op1 := rule "scm-op1" ["p"] (fr (q "p") (k .owl_equivalentProperty) (q "p"))
  [fr (q "p") kty (k .owl_ObjectProperty)]
def r_scm_dp := rule "scm-dp" ["p"] (fr (q "p") kspo (q "p")) [fr (q "p") kty (k .owl_DatatypeProperty)]
def r_scm_dp1 := rule "scm-dp1" ["p"] (fr (q "p") (k .owl_equivalentProperty) (q "p"))
  [fr (q "p") kty (k .owl_DatatypeProperty)]
def r_scm_spo := rule "scm-spo" ["p3", "p2", "p1"] (fr (q "p1") kspo (q "p3"))
  [fr (q "p1") kspo (q "p2"), fr (q "p2") kspo (q "p3")]
def r_scm_eqp1 := rule "scm-eqp1" ["p2", "p1"] (fr (q "p1") kspo (q "p2"))
  [fr (q "p1") (k .owl_equivalentProperty) (q "p2")]
def r_scm_eqp11 := rule "scm-eqp11" ["p2", "p1"] (fr (q "p2") kspo (q "p1"))
  [fr (q "p1") (k .owl_equivalentProperty) (q "p2")]
def r_scm_eqp2 := rule "scm-eqp2" ["p2", "p1"] (fr (q "p1") (k .owl_equivalentProperty) (q "p2"))
  [fr (q "p1") kspo (q "p2"), fr (q "p2") kspo (q "p1")]
def r_scm_dom1 := rule "scm-dom1" ["p", "c1", "c2"] (fr (q "p") (k .rdfs_domain) (q "c2"))
  [fr (q "p") (k .rdfs_domain) (q "c1"), fr (q "c1") ksco (q "c2")]
def r_scm_dom2 := rule "scm-dom2" ["c", "p2", "p1"] (fr (q "p1") (k .rdfs_domain) (q "c"))
  [fr (q "p2") (k .rdfs_domain) (q "c"), fr (q "p1") kspo (q "p2")]
def r_scm_rng1 := rule "scm-rng1" ["p", "c1", "c2"] (fr (q "p") (k .rdfs_range) (q "c2"))
  [fr (q "p") (k .rdfs_range) (q "c1"), fr (q "c1") ksco (q "c2")]
def r_scm_rng2 := rule "scm-rng2" ["c", "p2", "p1"] (fr (q "p1") (k .rdfs_range) (q "c"))
  [fr (q "p2") (k .rdfs_range) (q "c"), fr (q "p1") kspo (q "p2")]
def r_scm_hv := rule "scm-hv" ["c1", "c2", "i", "p2", "p1"] (fr (q "c1") ksco (q "c2"))
  [fr (q "c1") (k .owl_hasValue) (q "i"), fr (q "c1") (k .owl_onProperty) (q "p1"),
   fr (q "c2") (k .owl_hasValue) (q "i"), fr (q "c2") (k .owl_onProperty) (q "p2"),
   fr (q "p1") kspo (q "p2")]
def r_scm_svf1 := rule "scm-svf1" ["p", "y2", "c1", "c2", "y1"] (fr (q "c1") ksco (q "c2"))
  [fr (q "c1") (k .owl_someValuesFrom) (q "y1"), fr (q "c1") (k .owl_onProperty) (q "p"),
   fr (q "c2") (k .owl_someValuesFrom) (q "y2"), fr (q "c2") (k .owl_onProperty) (q "p"),
   fr (q "y1") ksco (q "y2")]
def r_scm_svf2 := rule "scm-svf2" ["c1", "c2", "y", "p2", "p1"] (fr (q "c1") ksco (q "c2"))
  [fr (q "c1") (k .owl_someValuesFrom) (q "y"), fr (q "c1") (k .owl_onProperty) (q "p1"),
   fr (q "c2") (k .owl_someValuesFrom) (q "y"), fr (q "c2") (k .owl_onProperty) (q "p2"),
   fr (q "p1") kspo (q "p2")]
def r_scm_avf1 := rule "scm-avf1" ["p", "y2", "c1", "c2", "y1"] (fr (q "c1") ksco (q "c2"))
  [fr (q "c1") (k .owl_allValuesFrom) (q "y1"), fr (q "c1") (k .owl_onProperty) (q "p"),
   fr (q "c2") (k .owl_allValuesFrom) (q "y2"), fr (q "c2") (k .owl_onProperty) (q "p"),
   fr (q "y1") ksco (q "y2")]
def r_scm_avf2 := rule "scm-avf2" ["c1", "c2", "y", "p2", "p1"] (fr (q "c2") ksco (q "c1"))
  [fr (q "c1") (k .owl_allValuesFrom) (q "y"), fr (q "c1") (k .owl_onProperty) (q "p1"),
   fr (q "c2") (k .owl_allValuesFrom) (q "y"), fr (q "c2") (k .owl_onProperty) (q "p2"),
   fr (q "p1") kspo (q "p2")]
def r_prp_npa1 := rule "prp-npa1" ["x", "i1", "p", "i2"] err
  [fr (q "x") (k .owl_sourceIndividual) (q "i1"), fr (q "x") (k .owl_assertionProperty) (q "p"),
   fr (q "x") (k .owl_targetIndividual) (q "i2"), fr (q "i1") (q "p") (q "i2")]
def r_prp_npa2 := rule "prp-npa2" ["x", "i", "p", "lt"] err
  [fr (q "x") (k .owl_sourceIndividual) (q "i"), fr (q "x") (k .owl_assertionProperty) (q "p"),
   fr (q "x") (k .owl_targetValue) (q "lt"), fr (q "i") (q "p") (q "lt")]
/-- The second (* <#cax-dw> *) clause of Appendix 7 (Observation 9: printed twice). -/
def r_cax_dw' := rule "cax-dw" ["c1", "c2", "x"] err
  [fr (q "c1") (k .owl_disjointWith) (q "c2"), fr (q "x") kty (q "c1"), fr (q "x") kty (q "c2")]
def r_cls_com := rule "cls-com" ["c1", "c2", "x"] err
  [fr (q "c1") (k .owl_complementOf) (q "c2"), fr (q "x") kty (q "c1"), fr (q "x") kty (q "c2")]

/-- Appendix 7, document "Simple triple rules", in document order (78 clauses). -/
def simpleTripleRules : List Rule :=
  [r_eq_ref, r_eq_ref1, r_eq_ref2, r_eq_sym, r_eq_trans, r_eq_rep_s, r_eq_rep_p, r_eq_rep_o,
   r_eq_diff1, r_prp_ap_label, r_prp_ap_comment, r_prp_ap_seeAlso, r_prp_ap_isDefinedBy,
   r_prp_ap_deprecated, r_prp_ap_priorVersion, r_prp_ap_backwardCompatibleWith,
   r_prp_ap_incompatibleWith, r_prp_dom, r_prp_rng, r_prp_fp, r_prp_ifp, r_prp_irp, r_prp_symp,
   r_prp_asyp, r_prp_trp, r_prp_spo1, r_prp_eqp1, r_prp_eqp2, r_prp_pdw, r_prp_inv1, r_prp_inv2,
   r_cls_thing, r_cls_nothing1, r_cls_nothing2, r_cls_svf1, r_cls_svf2, r_cls_avf, r_cls_hv1,
   r_cls_hv2, r_cls_maxc1, r_cls_maxc2, r_cls_maxqc1, r_cls_maxqc2, r_cls_maxqc3, r_cls_maxqc4,
   r_cax_sco, r_cax_eqc1, r_cax_eqc2, r_cax_dw, r_scm_cls, r_scm_cls1, r_scm_cls2, r_scm_cls3,
   r_scm_sco, r_scm_eqc1, r_scm_eqc11, r_scm_eqc2, r_scm_op, r_scm_op1, r_scm_dp, r_scm_dp1,
   r_scm_spo, r_scm_eqp1, r_scm_eqp11, r_scm_eqp2, r_scm_dom1, r_scm_dom2, r_scm_rng1, r_scm_rng2,
   r_scm_hv, r_scm_svf1, r_scm_svf2, r_scm_avf1, r_scm_avf2, r_prp_npa1, r_prp_npa2, r_cax_dw',
   r_cls_com]

example : simpleTripleRules.length = 78 := by decide +kernel

/-! ## Appendix 7, "List rules" (document 2 of 3); identical text in Sections 4.3.1-4.3.5 -/

def r_eq_diff2 := rule "eq-diff2" ["x", "y", "z1", "z2", "iz1", "iz2"] err
  [fr (q "x") kty (k .owl_AllDifferent), fr (q "x") (k .owl_members) (q "y"),
   lc (q "y") (q "z1"), ixo (q "iz1") (q "y") (q "z1"),
   lc (q "y") (q "z2"), ixo (q "iz2") (q "y") (q "z2"),
   nne (q "iz1") (q "iz2"), fr (q "z1") ksa (q "z2")]
def r_eq_diff3 := rule "eq-diff3" ["x", "y", "z1", "z2", "iz1", "iz2"] err
  [fr (q "x") kty (k .owl_AllDifferent), fr (q "x") (k .owl_distinctMembers) (q "y"),
   lc (q "y") (q "z1"), ixo (q "iz1") (q "y") (q "z1"),
   lc (q "y") (q "z2"), ixo (q "iz2") (q "y") (q "z2"),
   nne (q "iz1") (q "iz2"), fr (q "z1") ksa (q "z2")]
def r_prp_adp := rule "prp-adp" ["x", "y", "o", "v", "l", "ix", "iy", "r"] err
  [fr (q "r") kty (k .owl_AllDisjointProperties), fr (q "r") (k .owl_members) (q "l"),
   lc (q "l") (q "x"), ixo (q "ix") (q "l") (q "x"),
   lc (q "l") (q "y"), ixo (q "iy") (q "l") (q "y"),
   nne (q "ix") (q "iy"), .frame (q "o") [(q "x", q "v"), (q "y", q "v")]]
def r_cax_adc := rule "cax-adc" ["x", "y", "o", "l", "ix", "iy", "r"] err
  [fr (q "r") kty (k .owl_AllDisjointClasses), fr (q "r") (k .owl_members) (q "l"),
   lc (q "l") (q "x"), ixo (q "ix") (q "l") (q "x"),
   lc (q "l") (q "y"), ixo (q "iy") (q "l") (q "y"),
   nne (q "ix") (q "iy"), .frame (q "o") [(kty, q "x"), (kty, q "y")]]
def r_prp_spo2 := rule "prp-spo2" ["p", "last", "pc", "start"] (fr (q "start") (q "p") (q "last"))
  [fr (q "p") (k .owl_propertyChainAxiom) (q "pc"),
   .pred .checkChain [q "start", q "pc", q "last"]]
/-- Recursive _checkChain clause; ?next is used but not quantified (Observation 4). -/
def r_checkChain_rec := rule' ["start", "pc", "last", "p", "tl"]
  (.pred .checkChain [q "start", q "pc", q "last"])
  [.frame (q "pc") [(k .rdf_first, q "p"), (k .rdf_rest, q "tl")], fr (q "start") (q "p") (q "next"),
   .pred .checkChain [q "next", q "tl", q "last"]]
def r_checkChain_base := rule' ["start", "pc", "last", "p"]
  (.pred .checkChain [q "start", q "pc", q "last"])
  [.frame (q "pc") [(k .rdf_first, q "p"), (k .rdf_rest, k .rdf_nil)], fr (q "start") (q "p") (q "last")]
/-- The unlabelled prp-key clause printed before (* <#cls-int1> *) in Appendix 7, with the
variable ?c quantified twice: "Forall ?x ?y ?c ?u ?c" (Observation 5). -/
def r_prp_key_dup := rule' ["x", "y", "c", "u", "c"] (fr (q "x") ksa (q "y"))
  [fr (q "c") (k .owl_hasKey) (q "u"), fr (q "x") kty (q "c"), fr (q "y") kty (q "c"),
   .pred .sameKey [q "u", q "x", q "y"]]
/-- Recursive _sameKey clause; ?key, ?v, ?tl not quantified (Observation 4). -/
def r_sameKey_rec := rule' ["u", "x", "y"] (.pred .sameKey [q "u", q "x", q "y"])
  [.frame (q "u") [(k .rdf_first, q "key"), (k .rdf_rest, q "tl")],
   fr (q "x") (q "key") (q "v"), fr (q "y") (q "key") (q "v"), .pred .sameKey [q "tl", q "x", q "y"]]
/-- Base _sameKey clause; ?key, ?v not quantified (Observation 4). -/
def r_sameKey_base := rule' ["u", "x", "y"] (.pred .sameKey [q "u", q "x", q "y"])
  [.frame (q "u") [(k .rdf_first, q "key"), (k .rdf_rest, k .rdf_nil)],
   fr (q "x") (q "key") (q "v"), fr (q "y") (q "key") (q "v")]
def r_cls_int1 := rule "cls-int1" ["y", "c", "l"] (fr (q "y") kty (q "c"))
  [fr (q "c") (k .owl_intersectionOf) (q "l"), .pred .allTypes [q "l", q "y"]]
def r_allTypes_rec := rule' ["l", "y", "ty", "tl"] (.pred .allTypes [q "l", q "y"])
  [.frame (q "l") [(k .rdf_first, q "ty"), (k .rdf_rest, q "tl")], fr (q "y") kty (q "ty"),
   .pred .allTypes [q "tl", q "y"]]
def r_allTypes_base := rule' ["l", "y", "ty"] (.pred .allTypes [q "l", q "y"])
  [.frame (q "l") [(k .rdf_first, q "ty"), (k .rdf_rest, k .rdf_nil)], fr (q "y") kty (q "ty")]
def r_prp_key := rule "prp-key" ["x", "y", "c", "u"] (fr (q "x") ksa (q "y"))
  [fr (q "c") (k .owl_hasKey) (q "u"), fr (q "x") kty (q "c"), fr (q "y") kty (q "c"),
   .pred .sameKey [q "u", q "x", q "y"]]
def r_cls_uni := rule "cls-uni" ["y", "c", "l", "ci"] (fr (q "y") kty (q "c"))
  [fr (q "c") (k .owl_unionOf) (q "l"), lc (q "l") (q "ci"), fr (q "y") kty (q "ci")]
def r_cls_oo := rule "cls-oo" ["yi", "c", "l"] (fr (q "yi") kty (q "c"))
  [fr (q "c") (k .owl_oneOf) (q "l"), lc (q "l") (q "yi")]
def r_cls_int2 := rule "cls-int2" ["y", "c", "ci", "l"] (fr (q "y") kty (q "ci"))
  [fr (q "c") (k .owl_intersectionOf) (q "l"), lc (q "l") (q "ci"), fr (q "y") kty (q "c")]
def r_scm_int := rule "scm-int" ["c", "ci", "l"] (fr (q "c") ksco (q "ci"))
  [fr (q "c") (k .owl_intersectionOf) (q "l"), lc (q "l") (q "ci")]
def r_scm_uni := rule "scm-uni" ["c", "ci", "l"] (fr (q "ci") ksco (q "c"))
  [fr (q "c") (k .owl_unionOf) (q "l"), lc (q "l") (q "ci")]

/-- Appendix 7, document "List rules", in document order (21 clauses, of which the two
_sameKey clauses appear twice). -/
def listRules : List Rule :=
  [r_eq_diff2, r_eq_diff3, r_prp_adp, r_cax_adc, r_prp_spo2, r_checkChain_rec, r_checkChain_base,
   r_prp_key_dup, r_sameKey_rec, r_sameKey_base, r_cls_int1, r_allTypes_rec, r_allTypes_base,
   r_prp_key, r_sameKey_rec, r_sameKey_base, r_cls_uni, r_cls_oo, r_cls_int2, r_scm_int,
   r_scm_uni]

/-! ## Appendix 7, "Datatype rules" (document 3 of 3); Section 4.4.3 -/

/-- The datatype order of the dt-type2 and dt-not-type groups (31 datatypes; rdfs:Literal is
not in these groups). -/
def dtGroupOrder : List Dt :=
  [.PlainLiteral, .XMLLiteral, .decimal, .integer, .nonNegativeInteger, .nonPositiveInteger,
   .positiveInteger, .negativeInteger, .long, .int, .short, .byte, .unsignedLong, .unsignedInt,
   .unsignedShort, .unsignedByte, .float, .double, .string, .normalizedString, .token, .language,
   .Name, .NCName, .NMTOKEN, .boolean, .hexBinary, .base64Binary, .anyURI, .dateTime,
   .dateTimeStamp]

/-- One clause of the dt-type2 group: Forall ?s ?p ?lt (?lt[rdf:type->D rdf:type->rdfs:Literal]
:- And(?s[?p->?lt] External(pred:is-literal-D(?lt)))). -/
def dtType2Clause (d : Dt) : Rule :=
  rule "dt-type2" ["s", "p", "lt"] (.frame (q "lt") [(kty, kd d), (kty, kd .Literal)])
    [fr (q "s") (q "p") (q "lt"), .ext (.isLiteral d) [q "lt"]]

/-- (* <#dt-type2> *) Group (...) of Appendix 7 (31 clauses). -/
def dtType2Group : List Rule := dtGroupOrder.map dtType2Clause

/-- One clause of the dt-not-type group: Forall ?lt (rif:error() :- And(?lt[rdf:type->D]
External(pred:is-literal-not-D(?lt)))); `extra` adds the unused ?dt of the Section 4.4.3 copy. -/
def dtNotTypeClause (extra : Bool) (d : Dt) : Rule :=
  rule "dt-not-type" (if extra then ["lt", "dt"] else ["lt"]) err
    [fr (q "lt") kty (kd d), .ext (.isLiteralNot d) [q "lt"]]

/-- (* <#dt-not-type> *) Group (...) of Appendix 7 (31 clauses, all "Forall ?lt"). -/
def dtNotTypeGroup : List Rule := dtGroupOrder.map (dtNotTypeClause false)

/-- The dt-not-type group as printed in Section 4.4.3: the first seven clauses "Forall ?lt", the
remaining 24 "Forall ?lt ?dt". -/
def dtNotTypeGroup443 : List Rule :=
  (dtGroupOrder.take 7).map (dtNotTypeClause false) ++
  (dtGroupOrder.drop 7).map (dtNotTypeClause true)

/-- Section 4.4.3, "Type membership", (* <#dt-type2> *) Group: as printed it consists of the
same rif:error() clauses as the "Type checking" group (Observation 2). -/
def dtType2Group443 : List Rule := dtNotTypeGroup443

def r_eq_diff1_literal1 := rule "eq-diff1-literal1" ["x", "y", "s1", "s2", "p1", "p2"] err
  [fr (q "s1") (q "p1") (q "x"), fr (q "s2") (q "p2") (q "y"), fr (q "x") ksa (q "y"),
   .ext .literalNotIdentical [q "x", q "y"]]
def r_eq_diff1_literal2 := rule "eq-diff1-literal2" ["x", "y", "s1", "s2", "p1", "p2"] err
  [fr (q "s1") (q "p1") (q "x"), fr (q "s2") (q "p2") (q "y"), .eq (.arg (q "x")) (.arg (q "y")),
   fr (q "x") (k .owl_differentFrom) (q "y")]

/-- The order of the dt-type1 facts of Appendix 7 (32 facts). -/
def dtType1Order : List Dt :=
  [.PlainLiteral, .decimal, .integer, .double, .string, .dateTime, .XMLLiteral, .Literal,
   .nonNegativeInteger, .nonPositiveInteger, .positiveInteger, .negativeInteger, .long, .int,
   .short, .byte, .unsignedLong, .unsignedInt, .unsignedShort, .unsignedByte, .normalizedString,
   .token, .language, .Name, .NCName, .NMTOKEN, .float, .boolean, .hexBinary, .base64Binary,
   .anyURI, .dateTimeStamp]

/-- (* <#dt-type1-D> *) D[rdf:type -> rdfs:Datatype] -/
def dtType1Fact (d : Dt) : Rule := fact "dt-type1" (fr (kd d) kty (k .rdfs_Datatype))

/-- Appendix 7, document "Datatype rules", in document order. -/
def datatypeRules : List Rule :=
  dtType2Group ++ dtNotTypeGroup ++ [r_eq_diff1_literal1, r_eq_diff1_literal2] ++
  dtType1Order.map dtType1Fact

example : datatypeRules.length = 31 + 31 + 2 + 32 := by decide +kernel

/-- The complete fixed RIF Core rule set of Appendix 7 (three documents). -/
def appendix7 : List Rule := simpleTripleRules ++ listRules ++ datatypeRules

example : appendix7.length = 78 + 21 + 96 := by decide +kernel

/-! ## Section 4: the rules of the analysis that are not in Appendix 7 -/

/-- Section 4.2, the example translation of prp-pdw:
Forall ?p1 ?p2 ?x ?y (rif:error() :- And(?p1[owl:propertyDisjointWith->?p2] ?x[?p1->?y] ?x[?p2->?y])). -/
def sec42_example := rule' ["p1", "p2", "x", "y"] err
  [fr (q "p1") (k .owl_propertyDisjointWith) (q "p2"), fr (q "x") (q "p1") (q "y"),
   fr (q "x") (q "p2") (q "y")]

/-- Section 4.3.2: the "terminating fact" Forall ?start (_checkChain(?start rdf:nil ?start)),
"not safe and thus not within RIF Core". -/
def sec432_terminatingFact : Rule :=
  { vars := [("start", 0)], head := .pred .checkChain [q "start", k .rdf_nil, q "start"],
    impl := false }

/-- Section 4.3.2: the optimisation with _needCheckChain (four clauses; ?next unquantified as in
the unoptimised clause). -/
def sec432_needCheckChain : List Rule :=
  [rule' ["p", "pc"] (.pred .needCheckChain [q "pc"]) [fr (q "p") (k .owl_propertyChainAxiom) (q "pc")],
   rule' ["x", "y"] (.pred .needCheckChain [q "y"])
     [.pred .needCheckChain [q "x"], fr (q "x") (k .rdf_rest) (q "y")],
   rule' ["start", "pc", "last", "p", "tl"] (.pred .checkChain [q "start", q "pc", q "last"])
     [.pred .needCheckChain [q "pc"], .frame (q "pc") [(k .rdf_first, q "p"), (k .rdf_rest, q "tl")],
      fr (q "start") (q "p") (q "next"), .pred .checkChain [q "next", q "tl", q "last"]],
   rule' ["start", "pc", "last", "p"] (.pred .checkChain [q "start", q "pc", q "last"])
     [.pred .needCheckChain [q "pc"], .frame (q "pc") [(k .rdf_first, q "p"), (k .rdf_rest, k .rdf_nil)],
      fr (q "start") (q "p") (q "last")]]

/-- Section 4.4.2, the "naive translation" of dt-eq: Forall ?l1 ?l2 (?l1[owl:sameAs->l2] :-
?l1 = ?l2); the object is printed `l2` without '?', read as ?l2 (Observation 10). -/
def sec442_naiveDtEq := rule' ["l1", "l2"] (fr (q "l1") ksa (q "l2"))
  [.eq (.arg (q "l1")) (.arg (q "l2"))]

/-- Section 4.4.2, the "sufficient rendering of dt-eq" grounded in the literal vocabulary. -/
def sec442_groundedDtEq := rule' ["l1", "l2", "s1", "s2", "p1", "p2"] (fr (q "l1") ksa (q "l2"))
  [fr (q "s1") (q "p1") (q "l1"), fr (q "s2") (q "p2") (q "l2"), .eq (.arg (q "l1")) (.arg (q "l2"))]

/-! ## Checks on the transcribed rule sets -/

/-- The labels of the clauses of Appendix 7 that are not well formed (RIF-BLD: free variables
must be quantified, quantified variables distinct). Expected, from the text: the recursive
_checkChain clause (?next), the duplicate prp-key clause (?c twice), and the _sameKey clauses
(?key, ?v, ?tl), which occur twice. -/
theorem appendix7_illFormed :
    (appendix7.filter (fun r => !r.wellFormed)) =
      [r_checkChain_rec, r_prp_key_dup, r_sameKey_rec, r_sameKey_base, r_sameKey_rec,
       r_sameKey_base] := by decide +kernel

/-- The unquantified variables are exactly ?next, and ?key ?v ?tl / ?key ?v. -/
example : r_checkChain_rec.unquantified = [("next", 0)] ∧
    r_sameKey_rec.unquantified = [("key", 0), ("tl", 0), ("v", 0)] ∧
    r_sameKey_base.unquantified = [("key", 0), ("v", 0)] := by decide +kernel

/-- Every clause of Appendix 7 is safe in the sense of RIF Core 6.1 (with pred:list-contains
bound by its (b, u) pattern), so the fixed rule set is in the safe fragment once the missing
quantifiers are added. -/
theorem appendix7_safe : appendix7.all Rule.safe = true := by decide +kernel

/-- Section 4.3.2: "this universal fact is not safe and thus not within RIF Core". -/
theorem terminatingFact_unsafe : sec432_terminatingFact.safe = false := by decide +kernel

/-- Section 4.4.2: the naive dt-eq rule is unsafe; the grounded rendering is safe. -/
theorem naiveDtEq_unsafe : sec442_naiveDtEq.safe = false ∧ sec442_groundedDtEq.safe = true := by
  decide +kernel

/-- The optimised _needCheckChain clauses are safe. -/
example : sec432_needCheckChain.all Rule.safe = true := by decide +kernel

/-- Section 4.4.3: the printed "Type membership" group derives rif:error() and no rdf:type
triple, unlike the dt-type2 group of Appendix 7 (Observation 2). -/
theorem sec443_typeMembership_is_errors :
    dtType2Group443.all (fun r => r.head == err) = true ∧
    dtType2Group.all (fun r => r.head != err) = true := by decide +kernel

/-- The dt-type1 facts name exactly the 32 datatypes of OWL 2 Profiles 4.2.1. -/
theorem dtType1_matches_profiles :
    dtType1Order.length = 32 ∧ owl2rlDatatypes.all (fun d => dtType1Order.contains d) = true ∧
    dtType1Order.all (fun d => owl2rlDatatypes.contains d) = true := by decide +kernel

/-- The dt-type2 / dt-not-type groups cover all supported datatypes except rdfs:Literal. -/
example : owl2rlDatatypes.filter (fun d => !dtGroupOrder.contains d) = [.Literal] := by decide +kernel

end Owl2Verify.SemWeb.Full.OwlRlRif
