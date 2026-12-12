import Owl2Verify.SemWeb.Full.LdPatch.TestSuiteBase

/-! LD Patch test suite, manifest `turtle/manifest-ldpatch.ttl` (syntax): one theorem per test (see `TestSuiteBase`). -/

namespace Owl2Verify.SemWeb.Full.LdPatch.TestSuite
open Owl2Verify.SemWeb.Full.LdPatch

/-- `turtle-eval-bad-04` (NegativeSyntaxTest, `turtle/turtle-eval-bad-04.ldpatch`). -/
theorem t_turtle_eval_bad_04 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-eval-bad-04.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/{abc}> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-LITERAL2_with_langtag_and_datatype` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-LITERAL2_with_langtag_and_datatype.ldpatch`). -/
theorem t_turtle_syntax_bad_LITERAL2_with_langtag_and_datatype : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-LITERAL2_with_langtag_and_datatype.ldpatch")
    (cps! "Add {\n<http://example.org/resource> <http://example.org#pred> \"value\"@en^^<http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-blank-label-dot-end` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-blank-label-dot-end.ldpatch`). -/
theorem t_turtle_syntax_bad_blank_label_dot_end : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-blank-label-dot-end.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n_:b1. :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-esc-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-esc-01.ldpatch`). -/
theorem t_turtle_syntax_bad_esc_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-esc-01.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"a\\zb\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-esc-02` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-esc-02.ldpatch`). -/
theorem t_turtle_syntax_bad_esc_02 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-esc-02.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"\\uWXYZ\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-esc-03` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-esc-03.ldpatch`). -/
theorem t_turtle_syntax_bad_esc_03 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-esc-03.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"\\U0000WXYZ\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-esc-04` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-esc-04.ldpatch`). -/
theorem t_turtle_syntax_bad_esc_04 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-esc-04.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"\\U0000WXYZ\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-kw-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-kw-01.ldpatch`). -/
theorem t_turtle_syntax_bad_kw_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-kw-01.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s A :C .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-kw-02` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-kw-02.ldpatch`). -/
theorem t_turtle_syntax_bad_kw_02 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-kw-02.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\na :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-kw-03` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-kw-03.ldpatch`). -/
theorem t_turtle_syntax_bad_kw_03 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-kw-03.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p a .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-kw-04` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-kw-04.ldpatch`). -/
theorem t_turtle_syntax_bad_kw_04 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-kw-04.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\ntrue :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-kw-05` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-kw-05.ldpatch`). -/
theorem t_turtle_syntax_bad_kw_05 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-kw-05.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s true :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-lang-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-lang-01.ldpatch`). -/
theorem t_turtle_syntax_bad_lang_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-lang-01.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"string\"@1 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-ln-dash-start` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-ln-dash-start.ldpatch`). -/
theorem t_turtle_syntax_bad_ln_dash_start : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-ln-dash-start.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p :-o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-ln-escape` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-ln-escape.ldpatch`). -/
theorem t_turtle_syntax_bad_ln_escape : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-ln-escape.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p :o%2 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-ln-escape-start` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-ln-escape-start.ldpatch`). -/
theorem t_turtle_syntax_bad_ln_escape_start : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-ln-escape-start.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p :%2o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-missing-ns-dot-end` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-missing-ns-dot-end.ldpatch`). -/
theorem t_turtle_syntax_bad_missing_ns_dot_end : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-missing-ns-dot-end.ldpatch")
    (cps! "Add {\nvalid:s valid:p invalid.:o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-missing-ns-dot-start` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-missing-ns-dot-start.ldpatch`). -/
theorem t_turtle_syntax_bad_missing_ns_dot_start : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-missing-ns-dot-start.ldpatch")
    (cps! "Add {\n.undefined:s .undefined:p .undefined:o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-01.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-01.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n\n{ :a :q :c . } :p :z .\n\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-02` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-02.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_02 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-02.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n\n:a = :b .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-03` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-03.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_03 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-03.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n@prefix ns: <http://www.w3.org/2013/TurtleTests/p#> .\nAdd {\n\n:x.\n  ns:p.\n    ns:q :p :z .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-04` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-04.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_04 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-04.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n@prefix ns: <http://www.w3.org/2013/TurtleTests/p#> .\nAdd {\n\n:x^ns:p :p :z .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-05` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-05.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_05 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-05.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n\n:z is :p of :x .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-06` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-06.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_06 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-06.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n\n:a.:b.:c .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-07` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-07.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_07 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-07.ldpatch")
    (cps! "Add {\n@keywords a .\nx a Item .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-08` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-08.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_08 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-08.ldpatch")
    (cps! "Add {\n@keywords a .\nx a Item .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-09` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-09.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_09 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-09.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n\n:s => :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-10` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-10.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_10 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-10.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s <= :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-11` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-11.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_11 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-11.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n@forSome :x .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-12` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-12.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_12 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-12.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n@forAll :x .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-n3-extras-13` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-n3-extras-13.ldpatch`). -/
theorem t_turtle_syntax_bad_n3_extras_13 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-n3-extras-13.ldpatch")
    (cps! "Add {\n@keywords .\nx @a Item .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-ns-dot-end` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-ns-dot-end.ldpatch`). -/
theorem t_turtle_syntax_bad_ns_dot_end : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-ns-dot-end.ldpatch")
    (cps! "@prefix eg. : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\neg.:s eg.:p eg.:o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-ns-dot-start` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-ns-dot-start.ldpatch`). -/
theorem t_turtle_syntax_bad_ns_dot_start : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-ns-dot-start.ldpatch")
    (cps! "@prefix .eg : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n.eg:s .eg:p .eg:o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-num-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-num-01.ldpatch`). -/
theorem t_turtle_syntax_bad_num_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-num-01.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> 123.abc .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-num-02` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-num-02.ldpatch`). -/
theorem t_turtle_syntax_bad_num_02 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-num-02.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> 123e .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-num-03` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-num-03.ldpatch`). -/
theorem t_turtle_syntax_bad_num_03 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-num-03.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> 123abc .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-num-04` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-num-04.ldpatch`). -/
theorem t_turtle_syntax_bad_num_04 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-num-04.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> 0x123 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-num-05` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-num-05.ldpatch`). -/
theorem t_turtle_syntax_bad_num_05 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-num-05.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> +-1 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-number-dot-in-anon` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-number-dot-in-anon.ldpatch`). -/
theorem t_turtle_syntax_bad_number_dot_in_anon : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-number-dot-in-anon.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n\n:s\n\t:p [\n\t\t:p1 27.\n\t] .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-pname-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-pname-01.ldpatch`). -/
theorem t_turtle_syntax_bad_pname_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-pname-01.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:a~b :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-pname-02` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-pname-02.ldpatch`). -/
theorem t_turtle_syntax_bad_pname_02 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-pname-02.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:a%2 :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-pname-03` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-pname-03.ldpatch`). -/
theorem t_turtle_syntax_bad_pname_03 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-pname-03.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n\n:a\\u0039 :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-prefix-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-prefix-01.ldpatch`). -/
theorem t_turtle_syntax_bad_prefix_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-prefix-01.ldpatch")
    (cps! "Add {\n:s <http://www.w3.org/2013/TurtleTests/p> \"x\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-prefix-02` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-prefix-02.ldpatch`). -/
theorem t_turtle_syntax_bad_prefix_02 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-prefix-02.ldpatch")
    (cps! "@prefix rdf:     <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\nAdd {\n<http://www.w3.org/2013/TurtleTests/s> rdf:type :C .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-prefix-03` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-prefix-03.ldpatch`). -/
theorem t_turtle_syntax_bad_prefix_03 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-prefix-03.ldpatch")
    (cps! "@prefix ex: .\nAdd {\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-prefix-04` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-prefix-04.ldpatch`). -/
theorem t_turtle_syntax_bad_prefix_04 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-prefix-04.ldpatch")
    (cps! "@prefix <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-prefix-05` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-prefix-05.ldpatch`). -/
theorem t_turtle_syntax_bad_prefix_05 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-prefix-05.ldpatch")
    (cps! "@prefix x <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-string-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-string-01.ldpatch`). -/
theorem t_turtle_syntax_bad_string_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-string-01.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p \"abc' .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-string-02` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-string-02.ldpatch`). -/
theorem t_turtle_syntax_bad_string_02 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-string-02.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p 'abc\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-string-03` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-string-03.ldpatch`). -/
theorem t_turtle_syntax_bad_string_03 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-string-03.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p '''abc' .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-string-04` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-string-04.ldpatch`). -/
theorem t_turtle_syntax_bad_string_04 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-string-04.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p \"\"\"abc''' .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-string-05` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-string-05.ldpatch`). -/
theorem t_turtle_syntax_bad_string_05 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-string-05.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p \"\"\"abc\ndef\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-string-06` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-string-06.ldpatch`). -/
theorem t_turtle_syntax_bad_string_06 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-string-06.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n\n:s :p \"\"\"abc\"\"\"\"@en .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-string-07` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-string-07.ldpatch`). -/
theorem t_turtle_syntax_bad_string_07 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-string-07.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p '''abc''''@en .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-01.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-01.ldpatch")
    (cps! "Add {\n{ <http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> }\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-02` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-02.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_02 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-02.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> = <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-03` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-03.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_03 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-03.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> <http://www.w3.org/2013/TurtleTests/g> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-04` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-04.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_04 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-04.ldpatch")
    (cps! "Add {\n\"hello\" <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-05` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-05.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_05 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-05.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> \"hello\" <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-06` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-06.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_06 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-06.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> [] <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-07` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-07.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_07 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-07.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> _:p <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-09` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-09.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_09 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-09.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> . .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-10` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-10.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_10 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-10.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> . .\n<http://www.w3.org/2013/TurtleTests/s1> <http://www.w3.org/2013/TurtleTests/p1> <http://www.w3.org/2013/TurtleTests/o1> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-12` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-12.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_12 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-12.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-13` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-13.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_13 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-13.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-14` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-14.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_14 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-14.ldpatch")
    (cps! "Add {\n\"abc\" <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/p>  .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-15` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-15.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_15 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-15.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> \"abc\" <http://www.w3.org/2013/TurtleTests/p>  .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-16` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-16.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_16 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-16.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> [] <http://www.w3.org/2013/TurtleTests/p>  .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-struct-17` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-struct-17.ldpatch`). -/
theorem t_turtle_syntax_bad_struct_17 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-struct-17.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> _:a <http://www.w3.org/2013/TurtleTests/p>  .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-uri-01` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-uri-01.ldpatch`). -/
theorem t_turtle_syntax_bad_uri_01 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-uri-01.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/ space> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-uri-02` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-uri-02.ldpatch`). -/
theorem t_turtle_syntax_bad_uri_02 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-uri-02.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/\\u00ZZ11> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-uri-03` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-uri-03.ldpatch`). -/
theorem t_turtle_syntax_bad_uri_03 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-uri-03.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/\\U00ZZ1111> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-uri-04` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-uri-04.ldpatch`). -/
theorem t_turtle_syntax_bad_uri_04 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-uri-04.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/\\n> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bad-uri-05` (NegativeSyntaxTest, `turtle/turtle-syntax-bad-uri-05.ldpatch`). -/
theorem t_turtle_syntax_bad_uri_05 : negSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bad-uri-05.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/\\/> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-blank-label` (PositiveSyntaxTest, `turtle/turtle-syntax-blank-label.ldpatch`). -/
theorem t_turtle_syntax_blank_label : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-blank-label.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n_:0b :p :o . _:_b :p :o . _:b.0 :p :o . } .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-01` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-01.ldpatch`). -/
theorem t_turtle_syntax_bnode_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-01.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n[] :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-02` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-02.ldpatch`). -/
theorem t_turtle_syntax_bnode_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-02.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p [] .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-03` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-03.ldpatch`). -/
theorem t_turtle_syntax_bnode_03 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-03.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p [ :q :o ] .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-04` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-04.ldpatch`). -/
theorem t_turtle_syntax_bnode_04 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-04.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p [ :q1 :o1 ; :q2 :o2 ] .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-05` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-05.ldpatch`). -/
theorem t_turtle_syntax_bnode_05 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-05.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n[ :q1 :o1 ; :q2 :o2 ] :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-06` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-06.ldpatch`). -/
theorem t_turtle_syntax_bnode_06 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-06.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n_:a  :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-07` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-07.ldpatch`). -/
theorem t_turtle_syntax_bnode_07 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-07.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s  :p _:a .\n_:a  :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-08` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-08.ldpatch`). -/
theorem t_turtle_syntax_bnode_08 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-08.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n[ :p  :o ] .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-09` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-09.ldpatch`). -/
theorem t_turtle_syntax_bnode_09 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-09.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n[ :p  :o1,:2 ] .\n:s :p :o  .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-bnode-10` (PositiveSyntaxTest, `turtle/turtle-syntax-bnode-10.ldpatch`). -/
theorem t_turtle_syntax_bnode_10 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-bnode-10.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n\n:s1 :p :o .\n[ :p1  :o1 ; :p2 :o2 ] .\n:s2 :p :o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-datatypes-01` (PositiveSyntaxTest, `turtle/turtle-syntax-datatypes-01.ldpatch`). -/
theorem t_turtle_syntax_datatypes_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-datatypes-01.ldpatch")
    (cps! "@prefix xsd:     <http://www.w3.org/2001/XMLSchema#> .\nAdd {\n<s> <p> \"123\"^^xsd:byte .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-datatypes-02` (PositiveSyntaxTest, `turtle/turtle-syntax-datatypes-02.ldpatch`). -/
theorem t_turtle_syntax_datatypes_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-datatypes-02.ldpatch")
    (cps! "@prefix rdf:     <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n@prefix xsd:     <http://www.w3.org/2001/XMLSchema#> .\nAdd {\n<s> <p> \"123\"^^xsd:string .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-kw-01` (PositiveSyntaxTest, `turtle/turtle-syntax-kw-01.ldpatch`). -/
theorem t_turtle_syntax_kw_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-kw-01.ldpatch")
    (cps! "Add {\n<s> <p> true .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-kw-02` (PositiveSyntaxTest, `turtle/turtle-syntax-kw-02.ldpatch`). -/
theorem t_turtle_syntax_kw_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-kw-02.ldpatch")
    (cps! "Add {\n<s> <p> false .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-kw-03` (PositiveSyntaxTest, `turtle/turtle-syntax-kw-03.ldpatch`). -/
theorem t_turtle_syntax_kw_03 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-kw-03.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s a :C .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-lists-01` (PositiveSyntaxTest, `turtle/turtle-syntax-lists-01.ldpatch`). -/
theorem t_turtle_syntax_lists_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-lists-01.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p () .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-lists-02` (PositiveSyntaxTest, `turtle/turtle-syntax-lists-02.ldpatch`). -/
theorem t_turtle_syntax_lists_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-lists-02.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p (1 \"2\" :o) .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-lists-03` (PositiveSyntaxTest, `turtle/turtle-syntax-lists-03.ldpatch`). -/
theorem t_turtle_syntax_lists_03 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-lists-03.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n(1) :p (1) .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-lists-04` (PositiveSyntaxTest, `turtle/turtle-syntax-lists-04.ldpatch`). -/
theorem t_turtle_syntax_lists_04 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-lists-04.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n(()) :p (()) .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-lists-05` (PositiveSyntaxTest, `turtle/turtle-syntax-lists-05.ldpatch`). -/
theorem t_turtle_syntax_lists_05 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-lists-05.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n(1 2 (1 2)) :p (( \"a\") \"b\" :o) .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-ln-colons` (PositiveSyntaxTest, `turtle/turtle-syntax-ln-colons.ldpatch`). -/
theorem t_turtle_syntax_ln_colons : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-ln-colons.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s:1 :p:1 :o:1 .\n:s::2 :p::2 :o::2 .\n:3:s :3:p :3 .\n::s ::p ::o .\n::s: ::p: ::o: .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-ln-dots` (PositiveSyntaxTest, `turtle/turtle-syntax-ln-dots.ldpatch`). -/
theorem t_turtle_syntax_ln_dots : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-ln-dots.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s.1 :p.1 :o.1 .\n:s..2 :p..2 :o..2.\n:3.s :3.p :3.\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-ns-dots` (PositiveSyntaxTest, `turtle/turtle-syntax-ns-dots.ldpatch`). -/
theorem t_turtle_syntax_ns_dots : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-ns-dots.ldpatch")
    (cps! "@prefix e.g: <http://www.w3.org/2013/TurtleTests/> .\nAdd {\ne.g:s e.g:p e.g:o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-01` (PositiveSyntaxTest, `turtle/turtle-syntax-number-01.ldpatch`). -/
theorem t_turtle_syntax_number_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-01.ldpatch")
    (cps! "Add {\n<s> <p> 123 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-02` (PositiveSyntaxTest, `turtle/turtle-syntax-number-02.ldpatch`). -/
theorem t_turtle_syntax_number_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-02.ldpatch")
    (cps! "Add {\n<s> <p> -123 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-03` (PositiveSyntaxTest, `turtle/turtle-syntax-number-03.ldpatch`). -/
theorem t_turtle_syntax_number_03 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-03.ldpatch")
    (cps! "Add {\n<s> <p> +123 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-04` (PositiveSyntaxTest, `turtle/turtle-syntax-number-04.ldpatch`). -/
theorem t_turtle_syntax_number_04 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-04.ldpatch")
    (cps! "Add {\n<s> <p> 123.0 . \n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-05` (PositiveSyntaxTest, `turtle/turtle-syntax-number-05.ldpatch`). -/
theorem t_turtle_syntax_number_05 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-05.ldpatch")
    (cps! "Add {\n<s> <p> .1 . \n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-06` (PositiveSyntaxTest, `turtle/turtle-syntax-number-06.ldpatch`). -/
theorem t_turtle_syntax_number_06 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-06.ldpatch")
    (cps! "Add {\n<s> <p> -123.0 . \n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-07` (PositiveSyntaxTest, `turtle/turtle-syntax-number-07.ldpatch`). -/
theorem t_turtle_syntax_number_07 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-07.ldpatch")
    (cps! "Add {\n<s> <p> +123.0 . \n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-08` (PositiveSyntaxTest, `turtle/turtle-syntax-number-08.ldpatch`). -/
theorem t_turtle_syntax_number_08 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-08.ldpatch")
    (cps! "Add {\n<s> <p> 123.\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-09` (PositiveSyntaxTest, `turtle/turtle-syntax-number-09.ldpatch`). -/
theorem t_turtle_syntax_number_09 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-09.ldpatch")
    (cps! "Add {\n<s> <p> 123.0e1 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-10` (PositiveSyntaxTest, `turtle/turtle-syntax-number-10.ldpatch`). -/
theorem t_turtle_syntax_number_10 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-10.ldpatch")
    (cps! "Add {\n<s> <p> -123e-1 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-number-11` (PositiveSyntaxTest, `turtle/turtle-syntax-number-11.ldpatch`). -/
theorem t_turtle_syntax_number_11 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-number-11.ldpatch")
    (cps! "Add {\n<s> <p> 123.E+1 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-pname-esc-01` (PositiveSyntaxTest, `turtle/turtle-syntax-pname-esc-01.ldpatch`). -/
theorem t_turtle_syntax_pname_esc_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-pname-esc-01.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p :\\~\\.\\-\\!\\$\\&\\'\\(\\)\\*\\+\\,\\;\\=\\/\\?\\#\\@\\_\\%AA .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-pname-esc-02` (PositiveSyntaxTest, `turtle/turtle-syntax-pname-esc-02.ldpatch`). -/
theorem t_turtle_syntax_pname_esc_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-pname-esc-02.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p :0123\\~\\.\\-\\!\\$\\&\\'\\(\\)\\*\\+\\,\\;\\=\\/\\?\\#\\@\\_\\%AA123 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-pname-esc-03` (PositiveSyntaxTest, `turtle/turtle-syntax-pname-esc-03.ldpatch`). -/
theorem t_turtle_syntax_pname_esc_03 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-pname-esc-03.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:xyz\\~ :abc\\.:  : .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-prefix-04` (PositiveSyntaxTest, `turtle/turtle-syntax-prefix-04.ldpatch`). -/
theorem t_turtle_syntax_prefix_04 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-prefix-04.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p :%20 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-prefix-05` (PositiveSyntaxTest, `turtle/turtle-syntax-prefix-05.ldpatch`). -/
theorem t_turtle_syntax_prefix_05 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-prefix-05.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n: : : .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-prefix-06` (PositiveSyntaxTest, `turtle/turtle-syntax-prefix-06.ldpatch`). -/
theorem t_turtle_syntax_prefix_06 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-prefix-06.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n@prefix x: <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:a:b:c  x:d:e:f :::: .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-prefix-07` (PositiveSyntaxTest, `turtle/turtle-syntax-prefix-07.ldpatch`). -/
theorem t_turtle_syntax_prefix_07 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-prefix-07.ldpatch")
    (cps! "@prefix x: <http://www.w3.org/2013/TurtleTests/> .\nAdd {\nx:a-b-c  x:p x:o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-prefix-08` (PositiveSyntaxTest, `turtle/turtle-syntax-prefix-08.ldpatch`). -/
theorem t_turtle_syntax_prefix_08 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-prefix-08.ldpatch")
    (cps! "@prefix x: <http://www.w3.org/2013/TurtleTests/> .\nAdd {\nx:_  x:p_1 x:o .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-prefix-09` (PositiveSyntaxTest, `turtle/turtle-syntax-prefix-09.ldpatch`). -/
theorem t_turtle_syntax_prefix_09 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-prefix-09.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n@prefix x: <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:a%3E  x:%25 :a%3Eb .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-str-esc-01` (PositiveSyntaxTest, `turtle/turtle-syntax-str-esc-01.ldpatch`). -/
theorem t_turtle_syntax_str_esc_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-str-esc-01.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"a\\n\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-str-esc-02` (PositiveSyntaxTest, `turtle/turtle-syntax-str-esc-02.ldpatch`). -/
theorem t_turtle_syntax_str_esc_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-str-esc-02.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"a\\u0020b\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-str-esc-03` (PositiveSyntaxTest, `turtle/turtle-syntax-str-esc-03.ldpatch`). -/
theorem t_turtle_syntax_str_esc_03 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-str-esc-03.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"a\\U00000020b\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-01` (PositiveSyntaxTest, `turtle/turtle-syntax-string-01.ldpatch`). -/
theorem t_turtle_syntax_string_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-01.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"string\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-02` (PositiveSyntaxTest, `turtle/turtle-syntax-string-02.ldpatch`). -/
theorem t_turtle_syntax_string_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-02.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"string\"@en .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-03` (PositiveSyntaxTest, `turtle/turtle-syntax-string-03.ldpatch`). -/
theorem t_turtle_syntax_string_03 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-03.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"string\"@en-uk .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-04` (PositiveSyntaxTest, `turtle/turtle-syntax-string-04.ldpatch`). -/
theorem t_turtle_syntax_string_04 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-04.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> 'string' .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-05` (PositiveSyntaxTest, `turtle/turtle-syntax-string-05.ldpatch`). -/
theorem t_turtle_syntax_string_05 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-05.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> 'string'@en .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-06` (PositiveSyntaxTest, `turtle/turtle-syntax-string-06.ldpatch`). -/
theorem t_turtle_syntax_string_06 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-06.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> 'string'@en-uk .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-07` (PositiveSyntaxTest, `turtle/turtle-syntax-string-07.ldpatch`). -/
theorem t_turtle_syntax_string_07 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-07.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"\"\"abc\"\"def''ghi\"\"\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-08` (PositiveSyntaxTest, `turtle/turtle-syntax-string-08.ldpatch`). -/
theorem t_turtle_syntax_string_08 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-08.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"\"\"abc\ndef\"\"\" .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-09` (PositiveSyntaxTest, `turtle/turtle-syntax-string-09.ldpatch`). -/
theorem t_turtle_syntax_string_09 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-09.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> '''abc\ndef''' .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-10` (PositiveSyntaxTest, `turtle/turtle-syntax-string-10.ldpatch`). -/
theorem t_turtle_syntax_string_10 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-10.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> \"\"\"abc\ndef\"\"\"@en .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-string-11` (PositiveSyntaxTest, `turtle/turtle-syntax-string-11.ldpatch`). -/
theorem t_turtle_syntax_string_11 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-string-11.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> '''abc\ndef'''@en .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-struct-01` (PositiveSyntaxTest, `turtle/turtle-syntax-struct-01.ldpatch`). -/
theorem t_turtle_syntax_struct_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-struct-01.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p :o1 , :o2 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-struct-02` (PositiveSyntaxTest, `turtle/turtle-syntax-struct-02.ldpatch`). -/
theorem t_turtle_syntax_struct_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-struct-02.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p1 :o1 ;\n   :p2 :o2 .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-struct-03` (PositiveSyntaxTest, `turtle/turtle-syntax-struct-03.ldpatch`). -/
theorem t_turtle_syntax_struct_03 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-struct-03.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p1 :o1 ;\n   :p2 :o2 ;\n   .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-struct-04` (PositiveSyntaxTest, `turtle/turtle-syntax-struct-04.ldpatch`). -/
theorem t_turtle_syntax_struct_04 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-struct-04.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p1 :o1 ;;\n   :p2 :o2 \n   .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-struct-05` (PositiveSyntaxTest, `turtle/turtle-syntax-struct-05.ldpatch`). -/
theorem t_turtle_syntax_struct_05 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-struct-05.ldpatch")
    (cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\nAdd {\n:s :p1 :o1 ;\n   :p2 :o2 ;;\n   .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-uri-01` (PositiveSyntaxTest, `turtle/turtle-syntax-uri-01.ldpatch`). -/
theorem t_turtle_syntax_uri_01 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-uri-01.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-uri-02` (PositiveSyntaxTest, `turtle/turtle-syntax-uri-02.ldpatch`). -/
theorem t_turtle_syntax_uri_02 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-uri-02.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/\\u0053> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-uri-03` (PositiveSyntaxTest, `turtle/turtle-syntax-uri-03.ldpatch`). -/
theorem t_turtle_syntax_uri_03 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-uri-03.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/\\U00000053> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") = true := by decide +kernel

/-- `turtle-syntax-uri-04` (PositiveSyntaxTest, `turtle/turtle-syntax-uri-04.ldpatch`). -/
theorem t_turtle_syntax_uri_04 : posSyntax (cps! "http://example.org/ldpatch-testsuite/turtle/turtle-syntax-uri-04.ldpatch")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p>\n<scheme:!$%25&'()*+,-./0123456789:/@ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz~?#> .\n} .\n") = true := by decide +kernel

end Owl2Verify.SemWeb.Full.LdPatch.TestSuite
