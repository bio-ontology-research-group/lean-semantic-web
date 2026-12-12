import Owl2Verify.SemWeb.Full.LdPatch.TestSuiteBase

/-! LD Patch test suite, manifest `manifest.ttl`: one theorem per test (see `TestSuiteBase`). -/

namespace Owl2Verify.SemWeb.Full.LdPatch.TestSuite
open Owl2Verify.SemWeb.Full.LdPatch

/-- `empty` (PositiveEvaluationTest, `s_empty_patch.ldpatch`). -/
theorem t_empty : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    [] = true := by decide +kernel

/-- `add-1triple` (PositiveEvaluationTest, `add-1triple.ldpatch`). -/
theorem t_add_1triple : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "Add { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `add-abbr-1triple` (PositiveEvaluationTest, `add-abbr-1triple.ldpatch`). -/
theorem t_add_abbr_1triple : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "A { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `addnew-1triple` (PositiveEvaluationTest, `addnew-1triple.ldpatch`). -/
theorem t_addnew_1triple : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "AddNew { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `addnew-abbr-1triple` (PositiveEvaluationTest, `addnew-abbr-1triple.ldpatch`). -/
theorem t_addnew_abbr_1triple : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "AN { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `delete-1triple` (PositiveEvaluationTest, `delete-1triple.ldpatch`). -/
theorem t_delete_1triple : posEval (cps! "http://example.org/ldpatch-testsuite/2triples.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    (cps! "Delete { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    [] = true := by decide +kernel

/-- `delete-abbr-1triple` (PositiveEvaluationTest, `delete-abbr-1triple.ldpatch`). -/
theorem t_delete_abbr_1triple : posEval (cps! "http://example.org/ldpatch-testsuite/2triples.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    (cps! "D { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    [] = true := by decide +kernel

/-- `deleteexisting-1triple` (PositiveEvaluationTest, `deleteexisting-1triple.ldpatch`). -/
theorem t_deleteexisting_1triple : posEval (cps! "http://example.org/ldpatch-testsuite/2triples.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    (cps! "DeleteExisting { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    [] = true := by decide +kernel

/-- `deleteexisting-abbr-1triple` (PositiveEvaluationTest, `deleteexisting-abbr-1triple.ldpatch`). -/
theorem t_deleteexisting_abbr_1triple : posEval (cps! "http://example.org/ldpatch-testsuite/2triples.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    (cps! "DE { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    [] = true := by decide +kernel

/-- `bind` (PositiveEvaluationTest, `bind.ldpatch`). -/
theorem t_bind : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "Bind ?x <http://example.org/s2> .\n\nAdd { ?x <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `bind-abbr` (PositiveEvaluationTest, `bind-abbr.ldpatch`). -/
theorem t_bind_abbr : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "B ?x <http://example.org/s2> .\n\nAdd { ?x <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `bind-overriden` (PositiveEvaluationTest, `bind-overriden.ldpatch`). -/
theorem t_bind_overriden : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "Bind ?x <http://example.org/s1> .\nBind ?x <http://example.org/s2> .\n\nAdd { ?x <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `path-forward` (PositiveEvaluationTest, `path-forward.ldpatch`). -/
theorem t_path_forward : posEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x <http://example.org/s> / <http://example.org/p1> .\n\nAdd { ?x a <http://example.org/Found> } .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n_:bs a :Found.\n")
    [(.orig (cps! "bs"), .orig (cps! "bs")), (.orig (cps! "bsa"), .orig (cps! "bsa")), (.orig (cps! "bsb"), .orig (cps! "bsb")), (.orig (cps! "bi0"), .orig (cps! "bi0")), (.gen 0, .gen 0), (.orig (cps! "bi1"), .orig (cps! "bi1")), (.gen 1, .gen 1), (.orig (cps! "bi2"), .orig (cps! "bi2")), (.orig (cps! "bsas"), .orig (cps! "bsas")), (.orig (cps! "bp"), .orig (cps! "bp")), (.orig (cps! "bpa"), .orig (cps! "bpa")), (.orig (cps! "bpb"), .orig (cps! "bpb")), (.orig (cps! "bpas"), .orig (cps! "bpas"))] = true := by decide +kernel

/-- `path-backward` (PositiveEvaluationTest, `path-backward.ldpatch`). -/
theorem t_path_backward : posEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x <http://example.org/s> / ^<http://example.org/p1> .\n\nAdd {\n    ?x a <http://example.org/Found> .\n}.\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n_:bp a :Found.\n")
    [(.orig (cps! "bs"), .orig (cps! "bs")), (.orig (cps! "bsa"), .orig (cps! "bsa")), (.orig (cps! "bsb"), .orig (cps! "bsb")), (.orig (cps! "bi0"), .orig (cps! "bi0")), (.gen 0, .gen 0), (.orig (cps! "bi1"), .orig (cps! "bi1")), (.gen 1, .gen 1), (.orig (cps! "bi2"), .orig (cps! "bi2")), (.orig (cps! "bsas"), .orig (cps! "bsas")), (.orig (cps! "bp"), .orig (cps! "bp")), (.orig (cps! "bpa"), .orig (cps! "bpa")), (.orig (cps! "bpb"), .orig (cps! "bpb")), (.orig (cps! "bpas"), .orig (cps! "bpas"))] = true := by decide +kernel

/-- `path-at` (PositiveEvaluationTest, `path-at.ldpatch`). -/
theorem t_path_at : posEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x <http://example.org/s> / 1 .\n\nAdd { ?x a <http://example.org/Found> } .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n_:bi1 a :Found.\n")
    [(.orig (cps! "bs"), .orig (cps! "bs")), (.orig (cps! "bsa"), .orig (cps! "bsa")), (.orig (cps! "bsb"), .orig (cps! "bsb")), (.orig (cps! "bi0"), .orig (cps! "bi0")), (.gen 0, .gen 0), (.orig (cps! "bi1"), .orig (cps! "bi1")), (.gen 1, .gen 1), (.orig (cps! "bi2"), .orig (cps! "bi2")), (.orig (cps! "bsas"), .orig (cps! "bsas")), (.orig (cps! "bp"), .orig (cps! "bp")), (.orig (cps! "bpa"), .orig (cps! "bpa")), (.orig (cps! "bpb"), .orig (cps! "bpb")), (.orig (cps! "bpas"), .orig (cps! "bpas"))] = true := by decide +kernel

/-- `path-unicity` (PositiveEvaluationTest, `path-unicity.ldpatch`). -/
theorem t_path_unicity : posEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x <http://example.org/s> / <http://example.org/p1> ! .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    [(.orig (cps! "bs"), .orig (cps! "bs")), (.orig (cps! "bsa"), .orig (cps! "bsa")), (.orig (cps! "bsb"), .orig (cps! "bsb")), (.orig (cps! "bi0"), .orig (cps! "bi0")), (.gen 0, .gen 0), (.orig (cps! "bi1"), .orig (cps! "bi1")), (.gen 1, .gen 1), (.orig (cps! "bi2"), .orig (cps! "bi2")), (.orig (cps! "bsas"), .orig (cps! "bsas")), (.orig (cps! "bp"), .orig (cps! "bp")), (.orig (cps! "bpa"), .orig (cps! "bpa")), (.orig (cps! "bpb"), .orig (cps! "bpb")), (.orig (cps! "bpas"), .orig (cps! "bpas"))] = true := by decide +kernel

/-- `path-unicity-fail` (NegativeEvaluationTest, `path-unicity-fail.ldpatch`). -/
theorem t_path_unicity_fail : negEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x <http://example.org/s> / <http://example.org/p2> ! .\n") 422 = true := by decide +kernel

/-- `path-filter` (PositiveEvaluationTest, `path-filter.ldpatch`). -/
theorem t_path_filter : posEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x <http://example.org/s> / <http://example.org/p2> [  / <http://example.org/p1> ] .\n\nAdd { ?x a <http://example.org/Found> } .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n_:bsa a :Found.\n")
    [(.orig (cps! "bs"), .orig (cps! "bs")), (.orig (cps! "bsa"), .orig (cps! "bsa")), (.orig (cps! "bsb"), .orig (cps! "bsb")), (.orig (cps! "bi0"), .orig (cps! "bi0")), (.gen 0, .gen 0), (.orig (cps! "bi1"), .orig (cps! "bi1")), (.gen 1, .gen 1), (.orig (cps! "bi2"), .orig (cps! "bi2")), (.orig (cps! "bsas"), .orig (cps! "bsas")), (.orig (cps! "bp"), .orig (cps! "bp")), (.orig (cps! "bpa"), .orig (cps! "bpa")), (.orig (cps! "bpb"), .orig (cps! "bpb")), (.orig (cps! "bpas"), .orig (cps! "bpas"))] = true := by decide +kernel

/-- `path-filter-equal` (PositiveEvaluationTest, `path-filter-equal.ldpatch`). -/
theorem t_path_filter_equal : posEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x <http://example.org/s> / <http://example.org/p2> [  / <http://example.org/l> = \"b\" ] .\n\nAdd { ?x a <http://example.org/Found> } .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n_:bsb a :Found.\n")
    [(.orig (cps! "bs"), .orig (cps! "bs")), (.orig (cps! "bsa"), .orig (cps! "bsa")), (.orig (cps! "bsb"), .orig (cps! "bsb")), (.orig (cps! "bi0"), .orig (cps! "bi0")), (.gen 0, .gen 0), (.orig (cps! "bi1"), .orig (cps! "bi1")), (.gen 1, .gen 1), (.orig (cps! "bi2"), .orig (cps! "bi2")), (.orig (cps! "bsas"), .orig (cps! "bsas")), (.orig (cps! "bp"), .orig (cps! "bp")), (.orig (cps! "bpa"), .orig (cps! "bpa")), (.orig (cps! "bpb"), .orig (cps! "bpb")), (.orig (cps! "bpas"), .orig (cps! "bpas"))] = true := by decide +kernel

/-- `path-starting-with-literal` (PositiveEvaluationTest, `path-starting-with-literal.ldpatch`). -/
theorem t_path_starting_with_literal : posEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x \"a\" / ^<http://example.org/l> / ^<http://example.org/p2> .\n\nAdd { ?x a <http://example.org/Found> } .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n:s a :Found.\n")
    [(.orig (cps! "bs"), .orig (cps! "bs")), (.orig (cps! "bsa"), .orig (cps! "bsa")), (.orig (cps! "bsb"), .orig (cps! "bsb")), (.orig (cps! "bi0"), .orig (cps! "bi0")), (.gen 0, .gen 0), (.orig (cps! "bi1"), .orig (cps! "bi1")), (.gen 1, .gen 1), (.orig (cps! "bi2"), .orig (cps! "bi2")), (.orig (cps! "bsas"), .orig (cps! "bsas")), (.orig (cps! "bp"), .orig (cps! "bp")), (.orig (cps! "bpa"), .orig (cps! "bpa")), (.orig (cps! "bpb"), .orig (cps! "bpb")), (.orig (cps! "bpas"), .orig (cps! "bpas"))] = true := by decide +kernel

/-- `add-noop` (PositiveEvaluationTest, `add-1triple.ldpatch`). -/
theorem t_add_noop : posEval (cps! "http://example.org/ldpatch-testsuite/2triples.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    (cps! "Add { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `addnew-noop-fail` (NegativeEvaluationTest, `addnew-1triple.ldpatch`). -/
theorem t_addnew_noop_fail : negEval (cps! "http://example.org/ldpatch-testsuite/2triples.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    (cps! "AddNew { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n") 422 = true := by decide +kernel

/-- `delete-noop` (PositiveEvaluationTest, `delete-1triple.ldpatch`). -/
theorem t_delete_noop : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "Delete { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    [] = true := by decide +kernel

/-- `deleteexisting-noop-fail` (NegativeEvaluationTest, `deleteexisting-1triple.ldpatch`). -/
theorem t_deleteexisting_noop_fail : negEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "DeleteExisting { <http://example.org/s2> <http://example.org/p2> <http://example.org/o2> } .\n") 422 = true := by decide +kernel

/-- `cut` (PositiveEvaluationTest, `cut.ldpatch`). -/
theorem t_cut : posEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x <http://example.org/s> / <http://example.org/p2> [ / <http://example.org/l> = \"a\" ] .\n\nCut ?x .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    [(.orig (cps! "bs"), .orig (cps! "bs")), (.orig (cps! "bsb"), .orig (cps! "bsb")), (.orig (cps! "bi0"), .orig (cps! "bi0")), (.gen 0, .gen 0), (.orig (cps! "bi1"), .orig (cps! "bi1")), (.gen 1, .gen 1), (.orig (cps! "bi2"), .orig (cps! "bi2")), (.orig (cps! "bp"), .orig (cps! "bp")), (.orig (cps! "bpa"), .orig (cps! "bpa")), (.orig (cps! "bpb"), .orig (cps! "bpb")), (.orig (cps! "bpas"), .orig (cps! "bpas"))] = true := by decide +kernel

/-- `cut-abbr` (PositiveEvaluationTest, `cut-abbr.ldpatch`). -/
theorem t_cut_abbr : posEval (cps! "http://example.org/ldpatch-testsuite/paths.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsa, _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsa :l \"a\" ; :p1 _:bsas .\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    (cps! "Bind ?x <http://example.org/s> / <http://example.org/p2> [ / <http://example.org/l> = \"a\" ] .\n\nC ?x .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n@prefix : <http://example.org/> .\n\n:s :p1 _:bs ;\n   :p2 _:bsb ;\n   rdf:first _:bi0 ; rdf:rest ( _:bi1 _:bi2 ) ;\n.\n\n_:bsb :l \"b\" .\n\n_:bp :p1 :s .\n_:bpa :p2 :s .\n_:bpb :p2 :s .\n\n_:bpa :l \"a\" ; :p1 _:bpas .\n_:bpb :l \"b\" .\n\n")
    [(.orig (cps! "bs"), .orig (cps! "bs")), (.orig (cps! "bsb"), .orig (cps! "bsb")), (.orig (cps! "bi0"), .orig (cps! "bi0")), (.gen 0, .gen 0), (.orig (cps! "bi1"), .orig (cps! "bi1")), (.gen 1, .gen 1), (.orig (cps! "bi2"), .orig (cps! "bi2")), (.orig (cps! "bp"), .orig (cps! "bp")), (.orig (cps! "bpa"), .orig (cps! "bpa")), (.orig (cps! "bpb"), .orig (cps! "bpb")), (.orig (cps! "bpas"), .orig (cps! "bpas"))] = true := by decide +kernel

/-- `cut-fail` (NegativeEvaluationTest, `cut-fail.ldpatch`). -/
theorem t_cut_fail : negEval (cps! "http://example.org/ldpatch-testsuite/2triples_blank.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> _:genid1 .\n<http://example.org/s2> <http://example.org/p2> _:genid2 .\n")
    (cps! "Bind ?x <http://example.org/s2> / <http://example.org/p2> .\n\nDelete {\n  <http://example.org/s2> <http://example.org/p2> ?x\n} .\n\nCut ?x .\n") 422 = true := by decide +kernel

/-- `updatelist` (PositiveEvaluationTest, `updatelist.ldpatch`). -/
theorem t_updatelist : posEval (cps! "http://example.org/ldpatch-testsuite/spec_example4.ttl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..3 ( \"IPSUM DOLOR\" ) .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"IPSUM DOLOR\" \"sit\" \"amet\" ) .\n")
    [(.gen 0, .gen 0), (.gen 3, .gen 2), (.gen 4, .gen 3), (.fresh 0, .gen 1)] = true := by decide +kernel

/-- `updatelist-abbr` (PositiveEvaluationTest, `updatelist-abbr.ldpatch`). -/
theorem t_updatelist_abbr : posEval (cps! "http://example.org/ldpatch-testsuite/spec_example4.ttl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UL <#> <http://example.org/vocab#preferredLanguages> 1..3 ( \"IPSUM DOLOR\" ) .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"IPSUM DOLOR\" \"sit\" \"amet\" ) .\n")
    [(.gen 0, .gen 0), (.gen 3, .gen 2), (.gen 4, .gen 3), (.fresh 0, .gen 1)] = true := by decide +kernel

/-- `updatelist-nil` (PositiveEvaluationTest, `updatelist-nil.ldpatch`). -/
theorem t_updatelist_nil : posEval (cps! "http://example.org/ldpatch-testsuite/updatelist-nil.ttl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> () .\n<#2> <http://example.org/vocab#preferredLanguages> () .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> .. (\"fr\" \"en\") .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> (\"fr\" \"en\") .\n<#2> <http://example.org/vocab#preferredLanguages> () .\n")
    [(.fresh 0, .gen 0), (.fresh 1, .gen 1)] = true := by decide +kernel

/-- `updatelist-ambiguous` (NegativeEvaluationTest, `updatelist.ldpatch`). -/
theorem t_updatelist_ambiguous : negEval (cps! "http://example.org/ldpatch-testsuite/updatelist-ambiguous.ttl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ),\n  (\"mignonne\" \"allons\" \"voir\" \"si\" \"la\" \"rose\") .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..3 ( \"IPSUM DOLOR\" ) .\n") 422 = true := by decide +kernel

/-- `updatelist-not-a-list` (NegativeEvaluationTest, `updatelist.ldpatch`). -/
theorem t_updatelist_not_a_list : negEval (cps! "http://example.org/ldpatch-testsuite/updatelist-not-a-list.ttl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> \"lorem ipsum dolor sit amet\" .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..3 ( \"IPSUM DOLOR\" ) .\n") 422 = true := by decide +kernel

/-- `updatelist-malformed-2first` (NegativeEvaluationTest, `updatelist.ldpatch`). -/
theorem t_updatelist_malformed_2first : negEval (cps! "http://example.org/ldpatch-testsuite/updatelist-malformed-2first.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n\n<#> <http://example.org/vocab#preferredLanguages> [\n    rdf:first \"lorem\", \"ipsum\" ;\n    rdf:rest rdf:nil\n].\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..3 ( \"IPSUM DOLOR\" ) .\n") 422 = true := by decide +kernel

/-- `updatelist-malformed-2rest` (NegativeEvaluationTest, `updatelist.ldpatch`). -/
theorem t_updatelist_malformed_2rest : negEval (cps! "http://example.org/ldpatch-testsuite/updatelist-malformed-2rest.ttl")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>.\n\n<#> <http://example.org/vocab#preferredLanguages> [\n    rdf:first \"lorem\" ;\n    rdf:rest (\"ipsum\" \"dolor\" \"sit\" \"amen\"), rdf:nil\n].\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..3 ( \"IPSUM DOLOR\" ) .\n") 422 = true := by decide +kernel

/-- `updatelist-exceed-size` (NegativeEvaluationTest, `updatelist-exceed-size.ldpatch`). -/
theorem t_updatelist_exceed_size : negEval (cps! "http://example.org/ldpatch-testsuite/spec_example4.ttl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 0..6 ( \"LOREM\" \"IPSUM\" ) .\n") 422 = true := by decide +kernel

/-- `updatelist-exceed-size-negative` (NegativeEvaluationTest, `updatelist-exceed-size-negative.ldpatch`). -/
theorem t_updatelist_exceed_size_negative : negEval (cps! "http://example.org/ldpatch-testsuite/spec_example4.ttl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> -6.. ( \"LOREM\" \"IPSUM\" ) .\n") 422 = true := by decide +kernel

/-- `prefix-simple` (PositiveEvaluationTest, `prefix-simple.ldpatch`). -/
theorem t_prefix_simple : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "@prefix ns: <http://example.org/> .\nAdd { ns:s2 ns:p2 ns:o2 } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `prefix-override` (PositiveEvaluationTest, `prefix-override.ldpatch`). -/
theorem t_prefix_override : posEval (cps! "http://example.org/ldpatch-testsuite/1triple.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n")
    (cps! "@prefix ns: <http://example.org/another-ns#> .\n@prefix ns: <http://example.org/> .\nAdd { ns:s2 ns:p2 ns:o2 } .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> <http://example.org/o1> .\n<http://example.org/s2> <http://example.org/p2> <http://example.org/o2> .\n")
    [] = true := by decide +kernel

/-- `bnode-fresh` (PositiveEvaluationTest, `bnode-fresh.ldpatch`). -/
theorem t_bnode_fresh : posEval (cps! "http://example.org/ldpatch-testsuite/1triple_blank.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> _:genid1 .\n")
    (cps! "Add {\n  <http://example.org/s2> <http://example.org/p2> _:genid1\n} .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> _:genid1 .\n<http://example.org/s2> <http://example.org/p2> _:genid2 .\n")
    [(.orig (cps! "genid1"), .orig (cps! "genid1")), (.fresh 0, .orig (cps! "genid2"))] = true := by decide +kernel

/-- `bnode-not-deleted` (PositiveEvaluationTest, `bnode-no-delete.ldpatch`). -/
theorem t_bnode_not_deleted : posEval (cps! "http://example.org/ldpatch-testsuite/1triple_blank.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> _:genid1 .\n")
    (cps! "Delete {\n  <http://example.org/s1> <http://example.org/p1> _:genid1\n} .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> _:genid1 .\n")
    [(.orig (cps! "genid1"), .orig (cps! "genid1"))] = true := by decide +kernel

/-- `bnode-same-id` (PositiveEvaluationTest, `bnode-same-id.ldpatch`). -/
theorem t_bnode_same_id : posEval (cps! "http://example.org/ldpatch-testsuite/1triple_blank.nt")
    (cps! "<http://example.org/s1> <http://example.org/p1> _:genid1 .\n")
    (cps! "Add {\n  <http://example.org/s2> <http://example.org/p2> _:genid1\n} .\n\nAdd {\n  <http://example.org/s3> <http://example.org/p3> _:genid1\n} .\n")
    (cps! "<http://example.org/s1> <http://example.org/p1> _:genid1 .\n<http://example.org/s2> <http://example.org/p2> _:genid2 .\n<http://example.org/s3> <http://example.org/p3> _:genid2 .\n")
    [(.orig (cps! "genid1"), .orig (cps! "genid1")), (.fresh 0, .orig (cps! "genid2"))] = true := by decide +kernel

/-- `spec_examples-1-2-3` (PositiveEvaluationTest, `spec_example2.ldpatch`). -/
theorem t_spec_examples_1_2_3 : posEval (cps! "http://example.com/timbl")
    (cps! "@prefix schema: <http://schema.org/> .\n@prefix profile: <http://ogp.me/ns/profile#> .\n@prefix ex: <http://example.org/vocab#> .\n@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n<#> a schema:Person ;\n  schema:alternateName \"TimBL\" ;\n  profile:first_name \"Tim\" ;\n  profile:last_name \"Berners-Lee\" ;\n  schema:workLocation [ schema:name \"W3C/MIT\" ] ;\n  schema:performerIn _:b1, _:b2 ;\n  ex:preferredLanguages ( \"en\" \"fr\" ).\n\n_:b1 schema:name \"F2F5 - Linked Data Platform\" ;\n  schema:url <https://www.w3.org/2012/ldp/wiki/F2F5> .\n\n_:b2 a schema:Event ;\n  schema:name \"TED 2009\" ;\n  schema:startDate \"2009-02-04\" ;\n  schema:url <http://conferences.ted.com/TED2009/> .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n@prefix schema: <http://schema.org/> .\n@prefix profile: <http://ogp.me/ns/profile#> .\n@prefix ex: <http://example.org/vocab#> .\n\nDelete { <#> profile:first_name \"Tim\" } .\nAdd {\n  <#> profile:first_name \"Timothy\" ;\n    profile:image <https://example.org/timbl.jpg> .\n} .\n\nBind ?workLocation <#> / schema:workLocation .\nCut ?workLocation .\n\nUpdateList <#> ex:preferredLanguages 1..2 ( \"fr-CH\" ) .\n\nBind ?event <#> / schema:performerIn [ / schema:url = <https://www.w3.org/2012/ldp/wiki/F2F5> ]  .\nAdd { ?event rdf:type schema:Event } .\n\nBind ?ted <http://conferences.ted.com/TED2009/> / ^schema:url ! .\nDelete { ?ted schema:startDate \"2009-02-04\" } .\nAdd {\n  ?ted schema:location [\n    schema:name \"Long Beach, California\" ;\n    schema:geo [\n      schema:latitude \"33.7817\" ;\n      schema:longitude \"-118.2054\"\n    ]\n  ]\n} .\n")
    (cps! "@prefix schema: <http://schema.org/> .\n@prefix profile: <http://ogp.me/ns/profile#> .\n@prefix ex: <http://example.org/vocab#> .\n@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n<#> a schema:Person ;\n  schema:alternateName \"TimBL\" ;\n  profile:first_name \"Timothy\" ;\n  profile:last_name \"Berners-Lee\" ;\n  profile:image <https://example.org/timbl.jpg> ;\n  schema:performerIn _:b1, _:b2 ;\n  ex:preferredLanguages ( \"en\" \"fr-CH\" ) .\n\n_:b1 a schema:Event ;\n  schema:name \"F2F5 - Linked Data Platform\" ;\n  schema:url <https://www.w3.org/2012/ldp/wiki/F2F5> .\n\n_:b2 a schema:Event ;\n  schema:name \"TED 2009\" ;\n  schema:url <http://conferences.ted.com/TED2009/> ;\n  schema:location [\n    schema:name \"Long Beach, California\";\n    schema:geo [ schema:latitude \"33.7817\" ; schema:longitude \"-118.2054\" ]\n  ] .\n")
    [(.orig (cps! "b1"), .orig (cps! "b1")), (.orig (cps! "b2"), .orig (cps! "b2")), (.gen 1, .gen 0), (.fresh 0, .gen 1), (.fresh 1, .gen 2), (.fresh 2, .gen 3)] = true := by decide +kernel

/-- `spec_examples-4-5-6` (PositiveEvaluationTest, `spec_example5.ldpatch`). -/
theorem t_spec_examples_4_5_6 : posEval (cps! "http://example.com/timbl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..2 ( \"fr\" ) .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"fr\" \"dolor\" \"sit\" \"amet\" ) .\n")
    [(.gen 0, .gen 0), (.gen 2, .gen 2), (.gen 3, .gen 3), (.gen 4, .gen 4), (.fresh 0, .gen 1)] = true := by decide +kernel

/-- `spec_examples-4-7-8` (PositiveEvaluationTest, `spec_example7.ldpatch`). -/
theorem t_spec_examples_4_7_8 : posEval (cps! "http://example.com/timbl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 2..2 ( \"en\" \"fr\" ) .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"en\" \"fr\" \"dolor\" \"sit\" \"amet\" ) .\n")
    [(.gen 0, .gen 0), (.gen 1, .gen 1), (.gen 2, .gen 4), (.gen 3, .gen 5), (.gen 4, .gen 6), (.fresh 0, .gen 2), (.fresh 1, .gen 3)] = true := by decide +kernel

/-- `spec_examples-4-9-10` (PositiveEvaluationTest, `spec_example9.ldpatch`). -/
theorem t_spec_examples_4_9_10 : posEval (cps! "http://example.com/timbl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> .. ( \"en\" \"fr\" ) .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" \"en\" \"fr\" ) .\n")
    [(.gen 0, .gen 0), (.gen 1, .gen 1), (.gen 2, .gen 2), (.gen 3, .gen 3), (.gen 4, .gen 4), (.fresh 0, .gen 5), (.fresh 1, .gen 6)] = true := by decide +kernel

/-- `spec_examples-4-11-12` (PositiveEvaluationTest, `spec_example11.ldpatch`). -/
theorem t_spec_examples_4_11_12 : posEval (cps! "http://example.com/timbl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 2.. ( \"en\" \"fr\" ) .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"en\" \"fr\" ) .\n")
    [(.gen 0, .gen 0), (.gen 1, .gen 1), (.fresh 0, .gen 2), (.fresh 1, .gen 3)] = true := by decide +kernel

/-- `spec_examples-4-13-14` (PositiveEvaluationTest, `spec_example13.ldpatch`). -/
theorem t_spec_examples_4_13_14 : posEval (cps! "http://example.com/timbl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> -3.. ( \"en\" \"fr\" ) .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"en\" \"fr\" ) .\n")
    [(.gen 0, .gen 0), (.gen 1, .gen 1), (.fresh 0, .gen 2), (.fresh 1, .gen 3)] = true := by decide +kernel

/-- `spec_examples-4-15-16` (PositiveEvaluationTest, `spec_example15.ldpatch`). -/
theorem t_spec_examples_4_15_16 : posEval (cps! "http://example.com/timbl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..3 ( ) .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"sit\" \"amet\" ) .\n")
    [(.gen 0, .gen 0), (.gen 3, .gen 1), (.gen 4, .gen 2)] = true := by decide +kernel

/-- `spec_examples-4-17-18` (PositiveEvaluationTest, `spec_example17.ldpatch`). -/
theorem t_spec_examples_4_17_18 : posEval (cps! "http://example.com/timbl")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .\n")
    (cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 0.. ( ) .\n")
    (cps! "<#> <http://example.org/vocab#preferredLanguages> ( ) .\n")
    [] = true := by decide +kernel

/-- `spec_example24_positive` (PositiveEvaluationTest, `spec_example24_positive.ldpatch`). -/
theorem t_spec_example24_positive : posEval (cps! "http://example.com/pathological")
    (cps! "@prefix foaf:   <http://xmlns.com/foaf/0.1/>.\n@prefix schema: <http://schema.org/>.\n@prefix rdfs:   <http://www.w3.org/2000/01/rdf-schema#>.\n\n<#> foaf:name \"Alice\" ; foaf:knows _:b1, _:b2 .\n_:b1 a foaf:Person .\n_:b2 a foaf:Person ; schema:workLocation _:b3 .\n_:b3 schema:name \"W3C/MIT\" .\n")
    (cps! "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n@prefix schema: <http://schema.org/> .\n\nBind ?b3 \"W3C/MIT\" / ^schema:name .\nBind ?b2 ?b3 / ^schema:workLocation .\n\nAdd {\n    ?b2 rdfs:label \"b2\" .\n    ?b3 rdfs:label \"b3\" .\n} .\n")
    (cps! "@prefix foaf:   <http://xmlns.com/foaf/0.1/>.\n@prefix schema: <http://schema.org/>.\n@prefix rdfs:   <http://www.w3.org/2000/01/rdf-schema#>.\n\n\n<#> foaf:name \"Alice\" ; foaf:knows _:b1, _:b2 .\n_:b1 a foaf:Person .\n_:b2 a foaf:Person ; schema:workLocation _:b3 ; rdfs:label \"b2\".\n_:b3 schema:name \"W3C/MIT\" ; rdfs:label \"b3\" .\n")
    [(.orig (cps! "b1"), .orig (cps! "b1")), (.orig (cps! "b2"), .orig (cps! "b2")), (.orig (cps! "b3"), .orig (cps! "b3"))] = true := by decide +kernel

/-- `spec_example24_negative` (NegativeEvaluationTest, `spec_example24_negative.ldpatch`). -/
theorem t_spec_example24_negative : negEval (cps! "http://example.org/ldpatch-testsuite/spec_example24.ttl")
    (cps! "@prefix foaf:   <http://xmlns.com/foaf/0.1/>.\n@prefix schema: <http://schema.org/>.\n@prefix rdfs:   <http://www.w3.org/2000/01/rdf-schema#>.\n\n<#> foaf:name \"Alice\" ; foaf:knows _:b1, _:b2 .\n_:b1 a foaf:Person .\n_:b2 a foaf:Person ; schema:workLocation _:b3 .\n_:b3 schema:name \"W3C/MIT\" .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n@prefix schema: <http://schema.org/> .\n\nBind ?b1 schema:Person / ^rdf:type .\n\nAdd {\n    ?b1 rdfs:label \"b1\" .\n} .\n") 422 = true := by decide +kernel

end Owl2Verify.SemWeb.Full.LdPatch.TestSuite
