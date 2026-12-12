import Owl2Verify.SemWeb.Full.LdPatch.TestSuiteBase

/-! LD Patch test suite, manifest `manifest-syntax.ttl`: one theorem per test (see `TestSuiteBase`). -/

namespace Owl2Verify.SemWeb.Full.LdPatch.TestSuite
open Owl2Verify.SemWeb.Full.LdPatch

/-- `a_empty_graph.v` (NegativeSyntaxTest, `s_bad_a_empty_graph.v.ldpatch`). -/
theorem t_a_empty_graph_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_a_empty_graph.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nA {}.\n") = true := by decide +kernel

/-- `a_no_period.v` (NegativeSyntaxTest, `s_bad_a_no_period.v.ldpatch`). -/
theorem t_a_no_period_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_a_no_period.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nA { <http://example.org/s1> <http://example.org/p1> <http://example.org/o1> }\n") = true := by decide +kernel

/-- `a_var_as_object.v` (PositiveSyntaxTest, `s_a_var_as_object.v.ldpatch`). -/
theorem t_a_var_as_object_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_a_var_as_object.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/o2> .\n\nA { <http://example.org/s2> <http://example.org/p2> ?x } .\n") = true := by decide +kernel

/-- `a_var_as_predicate.v` (NegativeSyntaxTest, `s_bad_a_var_as_predicate.v.ldpatch`). -/
theorem t_a_var_as_predicate_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_a_var_as_predicate.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?p <http://example.org/p> .\nA {\n  <http://example.org/s> ?p <http://example.org/o>\n} .\n") = true := by decide +kernel

/-- `a_var_as_subject.v` (PositiveSyntaxTest, `s_a_var_as_subject.v.ldpatch`). -/
theorem t_a_var_as_subject_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_a_var_as_subject.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/s2> .\n\nA { ?x <http://example.org/p2> <http://example.org/o2> } .\n") = true := by decide +kernel

/-- `add_empty_graph` (NegativeSyntaxTest, `s_bad_add_empty_graph.ldpatch`). -/
theorem t_add_empty_graph : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_add_empty_graph.ldpatch")
    (cps! "Add {}.\n") = true := by decide +kernel

/-- `add_no_period` (NegativeSyntaxTest, `s_bad_add_no_period.ldpatch`). -/
theorem t_add_no_period : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_add_no_period.ldpatch")
    (cps! "Add { <http://example.org/s1> <http://example.org/p1> <http://example.org/o1> }\n") = true := by decide +kernel

/-- `add_var_as_object` (PositiveSyntaxTest, `s_add_var_as_object.ldpatch`). -/
theorem t_add_var_as_object : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_add_var_as_object.ldpatch")
    (cps! "Bind ?x <http://example.org/o2> .\n\nAdd { <http://example.org/s2> <http://example.org/p2> ?x } .\n") = true := by decide +kernel

/-- `add_var_as_predicate` (NegativeSyntaxTest, `s_bad_add_var_as_predicate.ldpatch`). -/
theorem t_add_var_as_predicate : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_add_var_as_predicate.ldpatch")
    (cps! "Bind ?p <http://example.org/p> .\nAdd {\n  <http://example.org/s> ?p <http://example.org/o>\n} .\n") = true := by decide +kernel

/-- `add_var_as_subject` (PositiveSyntaxTest, `s_add_var_as_subject.ldpatch`). -/
theorem t_add_var_as_subject : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_add_var_as_subject.ldpatch")
    (cps! "Bind ?x <http://example.org/s2> .\n\nAdd { ?x <http://example.org/p2> <http://example.org/o2> } .\n") = true := by decide +kernel

/-- `addnew_empty_graph.v` (NegativeSyntaxTest, `s_bad_addnew_empty_graph.v.ldpatch`). -/
theorem t_addnew_empty_graph_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_addnew_empty_graph.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nAddNew {}.\n") = true := by decide +kernel

/-- `addnew_no_period.v` (NegativeSyntaxTest, `s_bad_addnew_no_period.v.ldpatch`). -/
theorem t_addnew_no_period_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_addnew_no_period.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nAddNew { <http://example.org/s1> <http://example.org/p1> <http://example.org/o1> }\n") = true := by decide +kernel

/-- `addnew_var_as_object.v` (PositiveSyntaxTest, `s_addnew_var_as_object.v.ldpatch`). -/
theorem t_addnew_var_as_object_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_addnew_var_as_object.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/o2> .\n\nAddNew { <http://example.org/s2> <http://example.org/p2> ?x } .\n") = true := by decide +kernel

/-- `addnew_var_as_predicate.v` (NegativeSyntaxTest, `s_bad_addnew_var_as_predicate.v.ldpatch`). -/
theorem t_addnew_var_as_predicate_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_addnew_var_as_predicate.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?p <http://example.org/p> .\nAddNew {\n  <http://example.org/s> ?p <http://example.org/o>\n} .\n") = true := by decide +kernel

/-- `addnew_var_as_subject.v` (PositiveSyntaxTest, `s_addnew_var_as_subject.v.ldpatch`). -/
theorem t_addnew_var_as_subject_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_addnew_var_as_subject.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/s2> .\n\nAddNew { ?x <http://example.org/p2> <http://example.org/o2> } .\n") = true := by decide +kernel

/-- `an_empty_graph.v` (NegativeSyntaxTest, `s_bad_an_empty_graph.v.ldpatch`). -/
theorem t_an_empty_graph_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_an_empty_graph.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nAN {}.\n") = true := by decide +kernel

/-- `an_no_period.v` (NegativeSyntaxTest, `s_bad_an_no_period.v.ldpatch`). -/
theorem t_an_no_period_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_an_no_period.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nAN { <http://example.org/s1> <http://example.org/p1> <http://example.org/o1> }\n") = true := by decide +kernel

/-- `an_var_as_object.v` (PositiveSyntaxTest, `s_an_var_as_object.v.ldpatch`). -/
theorem t_an_var_as_object_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_an_var_as_object.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/o2> .\n\nAN { <http://example.org/s2> <http://example.org/p2> ?x } .\n") = true := by decide +kernel

/-- `an_var_as_predicate.v` (NegativeSyntaxTest, `s_bad_an_var_as_predicate.v.ldpatch`). -/
theorem t_an_var_as_predicate_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_an_var_as_predicate.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?p <http://example.org/p> .\nAN {\n  <http://example.org/s> ?p <http://example.org/o>\n} .\n") = true := by decide +kernel

/-- `an_var_as_subject.v` (PositiveSyntaxTest, `s_an_var_as_subject.v.ldpatch`). -/
theorem t_an_var_as_subject_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_an_var_as_subject.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/s2> .\n\nAN { ?x <http://example.org/p2> <http://example.org/o2> } .\n") = true := by decide +kernel

/-- `bind_no_path` (NegativeSyntaxTest, `s_bad_bind_no_path.ldpatch`). -/
theorem t_bind_no_path : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_bind_no_path.ldpatch")
    (cps! "Bind ?x .\n") = true := by decide +kernel

/-- `bind_no_period` (NegativeSyntaxTest, `s_bad_bind_no_period.ldpatch`). -/
theorem t_bind_no_period : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_bind_no_period.ldpatch")
    (cps! "Bind ?x <http://example.org/s1> / <http://example.org/p1>\n") = true := by decide +kernel

/-- `bind_no_var` (NegativeSyntaxTest, `s_bad_bind_no_var.ldpatch`). -/
theorem t_bind_no_var : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_bind_no_var.ldpatch")
    (cps! "Bind <http://example.org/s1> / <http://example.org/p1> .\n") = true := by decide +kernel

/-- `bind_var_unicode` (PositiveSyntaxTest, `s_bind_var_unicode.ldpatch`). -/
theorem t_bind_var_unicode : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_bind_var_unicode.ldpatch")
    (cps! "Bind ?Iñtërnâtiônàlizætiøn <http://ex.co/a> .\n") = true := by decide +kernel

/-- `c_bnode.v` (NegativeSyntaxTest, `s_bad_c_bnode.v.ldpatch`). -/
theorem t_c_bnode_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_c_bnode.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nC _:bn1 .\n") = true := by decide +kernel

/-- `c_iri.v` (NegativeSyntaxTest, `s_bad_c_iri.v.ldpatch`). -/
theorem t_c_iri_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_c_iri.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nC <http://example.org/iri> .\n") = true := by decide +kernel

/-- `c_no_period.v` (NegativeSyntaxTest, `s_bad_c_no_period.v.ldpatch`). -/
theorem t_c_no_period_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_c_no_period.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/s1> / <http://example.org/p1> .\nC ?x\n") = true := by decide +kernel

/-- `c_simple.v` (PositiveSyntaxTest, `s_c_simple.v.ldpatch`). -/
theorem t_c_simple_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_c_simple.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?var <http://example.org/s> .\n\nC ?var .\n") = true := by decide +kernel

/-- `cut_bnode` (NegativeSyntaxTest, `s_bad_cut_bnode.ldpatch`). -/
theorem t_cut_bnode : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_cut_bnode.ldpatch")
    (cps! "Cut _:bn1 .\n") = true := by decide +kernel

/-- `cut_iri` (NegativeSyntaxTest, `s_bad_cut_iri.ldpatch`). -/
theorem t_cut_iri : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_cut_iri.ldpatch")
    (cps! "Cut <http://example.org/iri> .\n") = true := by decide +kernel

/-- `cut_no_period` (NegativeSyntaxTest, `s_bad_cut_no_period.ldpatch`). -/
theorem t_cut_no_period : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_cut_no_period.ldpatch")
    (cps! "Bind ?x <http://example.org/s1> / <http://example.org/p1> .\nCut ?x\n") = true := by decide +kernel

/-- `cut_simple` (PositiveSyntaxTest, `s_cut_simple.ldpatch`). -/
theorem t_cut_simple : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_cut_simple.ldpatch")
    (cps! "Bind ?var <http://example.org/s> .\n\nCut ?var .\n") = true := by decide +kernel

/-- `d_empty_graph.v` (NegativeSyntaxTest, `s_bad_d_empty_graph.v.ldpatch`). -/
theorem t_d_empty_graph_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_d_empty_graph.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nD {}.\n") = true := by decide +kernel

/-- `d_no_period.v` (NegativeSyntaxTest, `s_bad_d_no_period.v.ldpatch`). -/
theorem t_d_no_period_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_d_no_period.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nD { <http://example.org/s1> <http://example.org/p1> <http://example.org/o1> }\n") = true := by decide +kernel

/-- `d_var_as_object.v` (PositiveSyntaxTest, `s_d_var_as_object.v.ldpatch`). -/
theorem t_d_var_as_object_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_d_var_as_object.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/o2> .\n\nD { <http://example.org/s2> <http://example.org/p2> ?x } .\n") = true := by decide +kernel

/-- `d_var_as_predicate.v` (NegativeSyntaxTest, `s_bad_d_var_as_predicate.v.ldpatch`). -/
theorem t_d_var_as_predicate_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_d_var_as_predicate.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?p <http://example.org/p> .\nD {\n  <http://example.org/s> ?p <http://example.org/o>\n} .\n") = true := by decide +kernel

/-- `d_var_as_subject.v` (PositiveSyntaxTest, `s_d_var_as_subject.v.ldpatch`). -/
theorem t_d_var_as_subject_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_d_var_as_subject.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/s2> .\n\nD { ?x <http://example.org/p2> <http://example.org/o2> } .\n") = true := by decide +kernel

/-- `de_empty_graph.v` (NegativeSyntaxTest, `s_bad_de_empty_graph.v.ldpatch`). -/
theorem t_de_empty_graph_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_de_empty_graph.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nDE {}.\n") = true := by decide +kernel

/-- `de_no_period.v` (NegativeSyntaxTest, `s_bad_de_no_period.v.ldpatch`). -/
theorem t_de_no_period_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_de_no_period.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nDE { <http://example.org/s1> <http://example.org/p1> <http://example.org/o1> }\n") = true := by decide +kernel

/-- `de_var_as_object.v` (PositiveSyntaxTest, `s_de_var_as_object.v.ldpatch`). -/
theorem t_de_var_as_object_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_de_var_as_object.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/o2> .\n\nDE { <http://example.org/s2> <http://example.org/p2> ?x } .\n") = true := by decide +kernel

/-- `de_var_as_predicate.v` (NegativeSyntaxTest, `s_bad_de_var_as_predicate.v.ldpatch`). -/
theorem t_de_var_as_predicate_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_de_var_as_predicate.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?p <http://example.org/p> .\nDE {\n  <http://example.org/s> ?p <http://example.org/o>\n} .\n") = true := by decide +kernel

/-- `de_var_as_subject.v` (PositiveSyntaxTest, `s_de_var_as_subject.v.ldpatch`). -/
theorem t_de_var_as_subject_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_de_var_as_subject.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/s2> .\n\nDE { ?x <http://example.org/p2> <http://example.org/o2> } .\n") = true := by decide +kernel

/-- `delete_empty_graph.v` (NegativeSyntaxTest, `s_bad_delete_empty_graph.v.ldpatch`). -/
theorem t_delete_empty_graph_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_delete_empty_graph.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nDelete {}.\n") = true := by decide +kernel

/-- `delete_no_period.v` (NegativeSyntaxTest, `s_bad_delete_no_period.v.ldpatch`). -/
theorem t_delete_no_period_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_delete_no_period.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nDelete { <http://example.org/s1> <http://example.org/p1> <http://example.org/o1> }\n") = true := by decide +kernel

/-- `delete_var_as_object.v` (PositiveSyntaxTest, `s_delete_var_as_object.v.ldpatch`). -/
theorem t_delete_var_as_object_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_delete_var_as_object.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/o2> .\n\nDelete { <http://example.org/s2> <http://example.org/p2> ?x } .\n") = true := by decide +kernel

/-- `delete_var_as_predicate.v` (NegativeSyntaxTest, `s_bad_delete_var_as_predicate.v.ldpatch`). -/
theorem t_delete_var_as_predicate_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_delete_var_as_predicate.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?p <http://example.org/p> .\nDelete {\n  <http://example.org/s> ?p <http://example.org/o>\n} .\n") = true := by decide +kernel

/-- `delete_var_as_subject.v` (PositiveSyntaxTest, `s_delete_var_as_subject.v.ldpatch`). -/
theorem t_delete_var_as_subject_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_delete_var_as_subject.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/s2> .\n\nDelete { ?x <http://example.org/p2> <http://example.org/o2> } .\n") = true := by decide +kernel

/-- `deleteexisting_empty_graph.v` (NegativeSyntaxTest, `s_bad_deleteexisting_empty_graph.v.ldpatch`). -/
theorem t_deleteexisting_empty_graph_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_deleteexisting_empty_graph.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nDeleteExisting {}.\n") = true := by decide +kernel

/-- `deleteexisting_no_period.v` (NegativeSyntaxTest, `s_bad_deleteexisting_no_period.v.ldpatch`). -/
theorem t_deleteexisting_no_period_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_deleteexisting_no_period.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nDeleteExisting { <http://example.org/s1> <http://example.org/p1> <http://example.org/o1> }\n") = true := by decide +kernel

/-- `deleteexisting_var_as_object.v` (PositiveSyntaxTest, `s_deleteexisting_var_as_object.v.ldpatch`). -/
theorem t_deleteexisting_var_as_object_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_deleteexisting_var_as_object.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/o2> .\n\nDeleteExisting { <http://example.org/s2> <http://example.org/p2> ?x } .\n") = true := by decide +kernel

/-- `deleteexisting_var_as_predicate.v` (NegativeSyntaxTest, `s_bad_deleteexisting_var_as_predicate.v.ldpatch`). -/
theorem t_deleteexisting_var_as_predicate_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_deleteexisting_var_as_predicate.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?p <http://example.org/p> .\nDeleteExisting {\n  <http://example.org/s> ?p <http://example.org/o>\n} .\n") = true := by decide +kernel

/-- `deleteexisting_var_as_subject.v` (PositiveSyntaxTest, `s_deleteexisting_var_as_subject.v.ldpatch`). -/
theorem t_deleteexisting_var_as_subject_v : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_deleteexisting_var_as_subject.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/s2> .\n\nDeleteExisting { ?x <http://example.org/p2> <http://example.org/o2> } .\n") = true := by decide +kernel

/-- `empty_patch` (PositiveSyntaxTest, `s_empty_patch.ldpatch`). -/
theorem t_empty_patch : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_empty_patch.ldpatch")
    (cps! "") = true := by decide +kernel

/-- `empty_patch_whitespace` (PositiveSyntaxTest, `s_empty_patch_whitespace.ldpatch`). -/
theorem t_empty_patch_whitespace : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_empty_patch_whitespace.ldpatch")
    (cps! "       \n       \n") = true := by decide +kernel

/-- `path_mixed` (PositiveSyntaxTest, `s_path_mixed.ldpatch`). -/
theorem t_path_mixed : posSyntax (cps! "http://example.org/ldpatch-testsuite/s_path_mixed.ldpatch")
    (cps! "Bind ?x <http://ex.co/s> / <http://ex.co/p1> ! / ^<http://ex.co/p2> [ / <http://ex.co/q1> / 1 / <http://ex.co/q2>][ / <http://ex.co/q3> / ^<http://ex.co/q4> = <http://ex.co/r>] .\n") = true := by decide +kernel

/-- `ul_bnode.v` (NegativeSyntaxTest, `s_bad_ul_bnode.v.ldpatch`). -/
theorem t_ul_bnode_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_bnode.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nUL <http://example.org/s1> <http://example.org/p1> 1..2 _:bn .\n") = true := by decide +kernel

/-- `ul_iri.v` (NegativeSyntaxTest, `s_bad_ul_iri.v.ldpatch`). -/
theorem t_ul_iri_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_iri.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nUL <http://example.org/s1> <http://example.org/p1> 1..2 <http://example.org/o1> .\n") = true := by decide +kernel

/-- `ul_literal.v` (NegativeSyntaxTest, `s_bad_ul_literal.v.ldpatch`). -/
theorem t_ul_literal_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_literal.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nUL <http://example.org/s1> <http://example.org/p1> 1..2 \"hello world\" .\n") = true := by decide +kernel

/-- `ul_no_period.v` (NegativeSyntaxTest, `s_bad_ul_no_period.v.ldpatch`). -/
theorem t_ul_no_period_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_no_period.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nUL <http://example.org/s1> <http://example.org/p1> 1..2 ()\n") = true := by decide +kernel

/-- `ul_no_predicate.v` (NegativeSyntaxTest, `s_bad_ul_no_predicate.v.ldpatch`). -/
theorem t_ul_no_predicate_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_no_predicate.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nUL <http://example.org/s1> <http://example.org/p1> .\nUL ?x 1..2 () .\n") = true := by decide +kernel

/-- `ul_no_slice.v` (NegativeSyntaxTest, `s_bad_ul_no_slice.v.ldpatch`). -/
theorem t_ul_no_slice_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_no_slice.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nUL <http://example.org/s1> <http://example.org/p1> () .\n") = true := by decide +kernel

/-- `ul_no_value.v` (NegativeSyntaxTest, `s_bad_ul_no_value.v.ldpatch`). -/
theorem t_ul_no_value_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_no_value.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nUL <http://example.org/s1> <http://example.org/p1> 1..2 .\n") = true := by decide +kernel

/-- `ul_single_index.v` (NegativeSyntaxTest, `s_bad_ul_single_index.v.ldpatch`). -/
theorem t_ul_single_index_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_single_index.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nUL <http://ex.co/lst> 1 () .\n") = true := by decide +kernel

/-- `ul_slice_wrong_order.v` (NegativeSyntaxTest, `s_bad_ul_slice_wrong_order.v.ldpatch`). -/
theorem t_ul_slice_wrong_order_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_slice_wrong_order.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nUL <http://ex.co/lst> 2..1 () .\n") = true := by decide +kernel

/-- `ul_var.v` (NegativeSyntaxTest, `s_bad_ul_var.v.ldpatch`). -/
theorem t_ul_var_v : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_ul_var.v.ldpatch")
    (cps! "@prefix THIS_FILE_WAS_GENERATED__DO_NOT_CHANGE_IT: <>.\nBind ?x <http://example.org/s2> / <http://example.org/p2> .\nUL <http://example.org/s1> <http://example.org/p1> 1..2 ?x .\n") = true := by decide +kernel

/-- `unbound_variable` (NegativeSyntaxTest, `s_bad_unbound_variable.ldpatch`). -/
theorem t_unbound_variable : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_unbound_variable.ldpatch")
    (cps! "Add { ?s <http://example.org/p> <http://example.org/o> }\n") = true := by decide +kernel

/-- `undeclared_prefix` (NegativeSyntaxTest, `s_bad_undeclared_prefix.ldpatch`). -/
theorem t_undeclared_prefix : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_undeclared_prefix.ldpatch")
    (cps! "Add { ns:s <http://example.org/p> <http://example.org/o> }\n") = true := by decide +kernel

/-- `updatelist_bnode` (NegativeSyntaxTest, `s_bad_updatelist_bnode.ldpatch`). -/
theorem t_updatelist_bnode : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_bnode.ldpatch")
    (cps! "UpdateList <http://example.org/s1> <http://example.org/p1> 1..2 _:bn .\n") = true := by decide +kernel

/-- `updatelist_iri` (NegativeSyntaxTest, `s_bad_updatelist_iri.ldpatch`). -/
theorem t_updatelist_iri : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_iri.ldpatch")
    (cps! "UpdateList <http://example.org/s1> <http://example.org/p1> 1..2 <http://example.org/o1> .\n") = true := by decide +kernel

/-- `updatelist_literal` (NegativeSyntaxTest, `s_bad_updatelist_literal.ldpatch`). -/
theorem t_updatelist_literal : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_literal.ldpatch")
    (cps! "UpdateList <http://example.org/s1> <http://example.org/p1> 1..2 \"hello world\" .\n") = true := by decide +kernel

/-- `updatelist_no_period` (NegativeSyntaxTest, `s_bad_updatelist_no_period.ldpatch`). -/
theorem t_updatelist_no_period : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_no_period.ldpatch")
    (cps! "UpdateList <http://example.org/s1> <http://example.org/p1> 1..2 ()\n") = true := by decide +kernel

/-- `updatelist_no_predicate` (NegativeSyntaxTest, `s_bad_updatelist_no_predicate.ldpatch`). -/
theorem t_updatelist_no_predicate : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_no_predicate.ldpatch")
    (cps! "UpdateList <http://example.org/s1> <http://example.org/p1> .\nUpdateList ?x 1..2 () .\n") = true := by decide +kernel

/-- `updatelist_no_slice` (NegativeSyntaxTest, `s_bad_updatelist_no_slice.ldpatch`). -/
theorem t_updatelist_no_slice : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_no_slice.ldpatch")
    (cps! "UpdateList <http://example.org/s1> <http://example.org/p1> () .\n") = true := by decide +kernel

/-- `updatelist_no_value` (NegativeSyntaxTest, `s_bad_updatelist_no_value.ldpatch`). -/
theorem t_updatelist_no_value : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_no_value.ldpatch")
    (cps! "UpdateList <http://example.org/s1> <http://example.org/p1> 1..2 .\n") = true := by decide +kernel

/-- `updatelist_single_index` (NegativeSyntaxTest, `s_bad_updatelist_single_index.ldpatch`). -/
theorem t_updatelist_single_index : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_single_index.ldpatch")
    (cps! "UpdateList <http://ex.co/lst> 1 () .\n") = true := by decide +kernel

/-- `updatelist_slice_wrong_order` (NegativeSyntaxTest, `s_bad_updatelist_slice_wrong_order.ldpatch`). -/
theorem t_updatelist_slice_wrong_order : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_slice_wrong_order.ldpatch")
    (cps! "UpdateList <http://ex.co/lst> 2..1 () .\n") = true := by decide +kernel

/-- `updatelist_var` (NegativeSyntaxTest, `s_bad_updatelist_var.ldpatch`). -/
theorem t_updatelist_var : negSyntax (cps! "http://example.org/ldpatch-testsuite/s_bad_updatelist_var.ldpatch")
    (cps! "Bind ?x <http://example.org/s2> / <http://example.org/p2> .\nUpdateList <http://example.org/s1> <http://example.org/p1> 1..2 ?x .\n") = true := by decide +kernel

end Owl2Verify.SemWeb.Full.LdPatch.TestSuite
