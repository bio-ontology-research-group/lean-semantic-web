import Owl2Verify.SemWeb.Full.TurtleFamily.Rfc3986
import Owl2Verify.SemWeb.Full.TurtleFamily.NQuads
import Owl2Verify.SemWeb.Full.TurtleFamily.TriG

/-!
# A sample of the W3C RDF 1.1 test suites

The W3C test suites for the four syntaxes (https://w3c.github.io/rdf-tests/rdf/rdf11/,
directories `rdf-n-triples`, `rdf-n-quads`, `rdf-turtle`, `rdf-trig`; manifests and test files
downloaded on 11 December 2026 to `semweb-audit-scratch/full/turtle-family/complete/tests/`).
The test documents below are transcribed literally from the downloaded files (one Lean string
per file), and each check states the outcome the manifest gives for the test:
* `...PositiveSyntax`: the document parses;
* `...NegativeSyntax`: it does not;
* `...Eval`: it parses, and its triples (quads) are isomorphic to those of the result file,
  read with the N-Triples (N-Quads) parser.

Relative IRIs are resolved with the RFC 3986 transcription (`rfcParams`), with the base IRI the
test suite uses: the URL of the test file.

The whole suites (70 N-Triples, 87 N-Quads, 313 Turtle, 356 TriG tests) were also run with a
scratch harness outside the repository; the results, and the tests where the translation and the
suite disagree, are listed in the coverage file.  The disagreeing tests that matter are stated
as theorems at the end of this file.
-/

namespace Owl2Verify.SemWeb.Full.TurtleFamily.TestSuite

/-- Base URL of a test file in the suite directory `d`. -/
def testBase (d f : String) : Text := cps ("https://w3c.github.io/rdf-tests/rdf/rdf11/" ++ d ++ "/" ++ f)

/-- N-Triples positive / negative syntax outcome. -/
def ntAccepts (d : Text) : Bool := (NTriples.parse (rfcParams []) true d).toOption.isSome
/-- N-Quads positive / negative syntax outcome. -/
def nqAccepts (d : Text) : Bool := (NQuads.parseQuads (rfcParams []) true d).toOption.isSome
/-- Turtle outcome, with the base of the test file. -/
def ttlAccepts (f : String) (d : Text) : Bool :=
  (Turtle.parse (rfcParams (testBase "rdf-turtle" f)) d).toOption.isSome
/-- TriG outcome, with the base of the test file. -/
def tgAccepts (f : String) (d : Text) : Bool :=
  (TriG.parseQuads (rfcParams (testBase "rdf-trig" f)) d).toOption.isSome

/-- Turtle evaluation test: isomorphic to the expected N-Triples document. -/
def ttlEval (f : String) (d r : Text) : Bool :=
  match Turtle.parse (rfcParams (testBase "rdf-turtle" f)) d, NTriples.parse (rfcParams []) true r with
  | .ok a, .ok b => isoTriples a.eraseDups b.eraseDups
  | _, _ => false

/-- TriG evaluation test: isomorphic to the expected N-Quads document. -/
def tgEval (f : String) (d r : Text) : Bool :=
  match TriG.parseQuads (rfcParams (testBase "rdf-trig" f)) d, NQuads.parseQuads (rfcParams []) true r with
  | .ok a, .ok b => isoQuads a.eraseDups b.eraseDups
  | _, _ => false

/-! ## Transcribed test documents -/

/-- W3C test `nt-syntax-uri-01` (TestNTriplesPositiveSyntax), file `nt-syntax-uri-01.nt`. -/
def nt_nt_syntax_uri_01 : Text := cps! "<http://example/s> <http://example/p> <http://example/o> .\n"

/-- W3C test `nt-syntax-string-01` (TestNTriplesPositiveSyntax), file `nt-syntax-string-01.nt`. -/
def nt_nt_syntax_string_01 : Text := cps! "<http://example/s> <http://example/p> \"string\" .\n"

/-- W3C test `nt-syntax-bnode-01` (TestNTriplesPositiveSyntax), file `nt-syntax-bnode-01.nt`. -/
def nt_nt_syntax_bnode_01 : Text := cps! "_:a  <http://example/p> <http://example/o> .\n"

/-- W3C test `nt-syntax-datatypes-01` (TestNTriplesPositiveSyntax), file `nt-syntax-datatypes-01.nt`. -/
def nt_nt_syntax_datatypes_01 : Text := cps! "<http://example/s> <http://example/p> \"123\"^^<http://www.w3.org/2001/XMLSchema#byte> .\n"

/-- W3C test `comment_following_triple` (TestNTriplesPositiveSyntax), file `comment_following_triple.nt`. -/
def nt_comment_following_triple : Text := cps! "<http://example/s> <http://example/p> <http://example/o> . # comment\n<http://example/s> <http://example/p> _:o . # comment\n<http://example/s> <http://example/p> \"o\" . # comment\n<http://example/s> <http://example/p> \"o\"^^<http://example/dt> . # comment\n<http://example/s> <http://example/p> \"o\"@en . # comment\n"

/-- W3C test `minimal_whitespace` (TestNTriplesPositiveSyntax), file `minimal_whitespace.nt`. -/
def nt_minimal_whitespace : Text := cps! "<http://example/s><http://example/p><http://example/o>.\n<http://example/s><http://example/p>\"Alice\".\n<http://example/s><http://example/p>_:o.\n_:s<http://example/p><http://example/o>.\n_:s<http://example/p>\"Alice\".\n_:s<http://example/p>_:bnode1.\n"

/-- W3C test `langtagged_string` (TestNTriplesPositiveSyntax), file `langtagged_string.nt`. -/
def nt_langtagged_string : Text := cps! "<http://a.example/s> <http://a.example/p> \"chat\"@en .\n"

/-- W3C test `lantag_with_subtag` (TestNTriplesPositiveSyntax), file `lantag_with_subtag.nt`. -/
def nt_lantag_with_subtag : Text := cps! "<http://example.org/ex#a> <http://example.org/ex#b> \"Cheers\"@en-UK .\n"

/-- W3C test `literal_with_UTF8_boundaries` (TestNTriplesPositiveSyntax), file `literal_with_UTF8_boundaries.nt`. -/
def nt_literal_with_UTF8_boundaries : Text := cps! "<http://a.example/s> <http://a.example/p> \"߿ࠀ࿿က쿿퀀퟿�𐀀𿿽񀀀󿿽􀀀􏿽\" .\n"

/-- W3C test `nt-syntax-bad-struct-01` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-struct-01.nt`. -/
def nt_nt_syntax_bad_struct_01 : Text := cps! "<http://example/s> <http://example/p> <http://example/o>, <http://example/o2> .\n"

/-- W3C test `nt-syntax-bad-lang-01` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-lang-01.nt`. -/
def nt_nt_syntax_bad_lang_01 : Text := cps! "# Bad lang tag\n<http://example/s> <http://example/p> \"string\"@1 .\n"

/-- W3C test `nt-syntax-bad-esc-01` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-esc-01.nt`. -/
def nt_nt_syntax_bad_esc_01 : Text := cps! "# Bad string escape\n<http://example/s> <http://example/p> \"a\\zb\" .\n"

/-- W3C test `nt-syntax-bad-uri-01` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-uri-01.nt`. -/
def nt_nt_syntax_bad_uri_01 : Text := cps! "# Bad IRI : space.\n<http://example/ space> <http://example/p> <http://example/o> .\n"

/-- W3C test `nt-syntax-bad-string-01` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-string-01.nt`. -/
def nt_nt_syntax_bad_string_01 : Text := cps! "<http://example/s> <http://example/p> \"abc' .\n"

/-- W3C test `nt-syntax-bad-num-01` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-num-01.nt`. -/
def nt_nt_syntax_bad_num_01 : Text := cps! "<http://example/s> <http://example/p> 1 .\n"

/-- W3C test `nt-syntax-bad-prefix-01` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-prefix-01.nt`. -/
def nt_nt_syntax_bad_prefix_01 : Text := cps! "@prefix : <http://example/> .\n"

/-- W3C test `nt-syntax-bad-uri-06` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-uri-06.nt`. -/
def nt_nt_syntax_bad_uri_06 : Text := cps! "# No relative IRIs in N-Triples\n<s> <http://example/p> <http://example/o> .\n"

/-- W3C test `nt-syntax-bad-string-05` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-string-05.nt`. -/
def nt_nt_syntax_bad_string_05 : Text := cps! "<http://example/s> <http://example/p> \"\"\"abc\"\"\" .\n"

/-- W3C test `nt-syntax-bad-bnode-01` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-bnode-01.nt`. -/
def nt_nt_syntax_bad_bnode_01 : Text := cps! "_::a  <http://example/p> <http://example/o> .\n"

/-- W3C test `nt-syntax-bad-bnode-02` (TestNTriplesNegativeSyntax), file `nt-syntax-bad-bnode-02.nt`. -/
def nt_nt_syntax_bad_bnode_02 : Text := cps! "_:abc:def  <http://example/p> <http://example/o> .\n"

/-- W3C test `nq-syntax-uri-01` (TestNQuadsPositiveSyntax), file `nq-syntax-uri-01.nq`. -/
def nq_nq_syntax_uri_01 : Text := cps! "<http://example/s> <http://example/p> <http://example/o> <http://example/g> ."

/-- W3C test `nq-syntax-bnode-01` (TestNQuadsPositiveSyntax), file `nq-syntax-bnode-01.nq`. -/
def nq_nq_syntax_bnode_01 : Text := cps! "<http://example/s> <http://example/p> <http://example/o> _:g ."

/-- W3C test `nq-syntax-bnode-02` (TestNQuadsPositiveSyntax), file `nq-syntax-bnode-02.nq`. -/
def nq_nq_syntax_bnode_02 : Text := cps! "_:s <http://example/p> <http://example/o> _:g ."

/-- W3C test `nq-syntax-bad-literal-01` (TestNQuadsNegativeSyntax), file `nq-syntax-bad-literal-01.nq`. -/
def nq_nq_syntax_bad_literal_01 : Text := cps! "<http://example/s> <http://example/p> <http://example/o> \"o\" ."

/-- W3C test `nq-syntax-bad-literal-02` (TestNQuadsNegativeSyntax), file `nq-syntax-bad-literal-02.nq`. -/
def nq_nq_syntax_bad_literal_02 : Text := cps! "<http://example/s> <http://example/p> <http://example/o> \"o\"@en ."

/-- W3C test `nq-syntax-bad-uri-01` (TestNQuadsNegativeSyntax), file `nq-syntax-bad-uri-01.nq`. -/
def nq_nq_syntax_bad_uri_01 : Text := cps! "# No relative IRIs in N-Quads\n<http://example/s> <http://example/p> <http://example/o> <g>.\n"

/-- W3C test `nq-syntax-bad-quint-01` (TestNQuadsNegativeSyntax), file `nq-syntax-bad-quint-01.nq`. -/
def nq_nq_syntax_bad_quint_01 : Text := cps! "# N-Quads rejects a quint\n<http://example/s> <http://example/p> <http://example/o> <http://example/g> <http://example/n> .\n"

/-- W3C test `IRI_subject` (TestTurtleEval), file `IRI_subject.ttl`. -/
def ttl_IRI_subject : Text := cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n"
/-- Expected result of `IRI_subject`, file `IRI_spo.nt`. -/
def ttl_IRI_subject_result : Text := cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n"

/-- W3C test `IRI_with_four_digit_numeric_escape` (TestTurtleEval), file `IRI_with_four_digit_numeric_escape.ttl`. -/
def ttl_IRI_with_four_digit_numeric_escape : Text := cps! "<http://a.example/\\u0073> <http://a.example/p> <http://a.example/o> .\n"
/-- Expected result of `IRI_with_four_digit_numeric_escape`, file `IRI_spo.nt`. -/
def ttl_IRI_with_four_digit_numeric_escape_result : Text := cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n"

/-- W3C test `bareword_a_predicate` (TestTurtleEval), file `bareword_a_predicate.ttl`. -/
def ttl_bareword_a_predicate : Text := cps! "<http://a.example/s> a <http://a.example/o> .\n"
/-- Expected result of `bareword_a_predicate`, file `bareword_a_predicate.nt`. -/
def ttl_bareword_a_predicate_result : Text := cps! "<http://a.example/s> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://a.example/o> .\n"

/-- W3C test `bareword_decimal` (TestTurtleEval), file `bareword_decimal.ttl`. -/
def ttl_bareword_decimal : Text := cps! "<http://a.example/s> <http://a.example/p> 1.0 .\n"
/-- Expected result of `bareword_decimal`, file `bareword_decimal.nt`. -/
def ttl_bareword_decimal_result : Text := cps! "<http://a.example/s> <http://a.example/p> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n"

/-- W3C test `bareword_double` (TestTurtleEval), file `bareword_double.ttl`. -/
def ttl_bareword_double : Text := cps! "<http://a.example/s> <http://a.example/p> 1E0 .\n"
/-- Expected result of `bareword_double`, file `bareword_double.nt`. -/
def ttl_bareword_double_result : Text := cps! "<http://a.example/s> <http://a.example/p> \"1E0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n"

/-- W3C test `collection_object` (TestTurtleEval), file `collection_object.ttl`. -/
def ttl_collection_object : Text := cps! "<http://a.example/s> <http://a.example/p> (1) .\n"
/-- Expected result of `collection_object`, file `collection_object.nt`. -/
def ttl_collection_object_result : Text := cps! "<http://a.example/s> <http://a.example/p> _:el1 .\n_:el1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:el1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n"

/-- W3C test `nested_collection` (TestTurtleEval), file `nested_collection.ttl`. -/
def ttl_nested_collection : Text := cps! "<http://a.example/s> <http://a.example/p> ((1)) .\n"
/-- Expected result of `nested_collection`, file `nested_collection.nt`. -/
def ttl_nested_collection_result : Text := cps! "<http://a.example/s> <http://a.example/p> _:outerEl1 .\n_:outerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> _:innerEl1 .\n_:innerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:innerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n_:outerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n"

/-- W3C test `old_style_base` (TestTurtleEval), file `old_style_base.ttl`. -/
def ttl_old_style_base : Text := cps! "@base <http://a.example/>.\n<s> <http://a.example/p> <http://a.example/o> .\n"
/-- Expected result of `old_style_base`, file `IRI_spo.nt`. -/
def ttl_old_style_base_result : Text := cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n"

/-- W3C test `SPARQL_style_prefix` (TestTurtleEval), file `SPARQL_style_prefix.ttl`. -/
def ttl_SPARQL_style_prefix : Text := cps! "PREFIX p: <http://a.example/>\np:s <http://a.example/p> <http://a.example/o> .\n"
/-- Expected result of `SPARQL_style_prefix`, file `IRI_spo.nt`. -/
def ttl_SPARQL_style_prefix_result : Text := cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n"

/-- W3C test `LITERAL_LONG2_with_REVERSE_SOLIDUS` (TestTurtleEval), file `LITERAL_LONG2_with_REVERSE_SOLIDUS.ttl`. -/
def ttl_LITERAL_LONG2_with_REVERSE_SOLIDUS : Text := cps! "@prefix : <http://example.org/ns#> .\n\n:s :p1 \"\"\"test-\\\\\"\"\" .\n"
/-- Expected result of `LITERAL_LONG2_with_REVERSE_SOLIDUS`, file `LITERAL_LONG2_with_REVERSE_SOLIDUS.nt`. -/
def ttl_LITERAL_LONG2_with_REVERSE_SOLIDUS_result : Text := cps! "<http://example.org/ns#s> <http://example.org/ns#p1> \"test-\\\\\" .\n"

/-- W3C test `literal_with_escaped_BACKSPACE` (TestTurtleEval), file `literal_with_escaped_BACKSPACE.ttl`. -/
def ttl_literal_with_escaped_BACKSPACE : Text := cps! "<http://a.example/s> <http://a.example/p> '\\b' .\n"
/-- Expected result of `literal_with_escaped_BACKSPACE`, file `literal_with_BACKSPACE.nt`. -/
def ttl_literal_with_escaped_BACKSPACE_result : Text := cps! "<http://a.example/s> <http://a.example/p> \"\\u0008\" .\n"

/-- W3C test `labeled_blank_node_with_non_leading_extras` (TestTurtleEval), file `labeled_blank_node_with_non_leading_extras.ttl`. -/
def ttl_labeled_blank_node_with_non_leading_extras : Text := cps! "<http://a.example/s> <http://a.example/p> _:a·̀ͯ‿.⁀ .\n"
/-- Expected result of `labeled_blank_node_with_non_leading_extras`, file `labeled_blank_node_object.nt`. -/
def ttl_labeled_blank_node_with_non_leading_extras_result : Text := cps! "<http://a.example/s> <http://a.example/p> _:b1 .\n"

/-- W3C test `turtle-subm-27` (TestTurtleEval), file `turtle-subm-27.ttl`. -/
def ttl_turtle_subm_27 : Text := cps! "# In-scope base URI is <https://w3c.github.io/tests/rdf/rdf11/rdf-turtle/turtle-subm-27.ttl> at this point\n<a1> <b1> <c1> .\n@base <http://example.org/ns/> .\n# In-scope base URI is http://example.org/ns/ at this point\n<a2> <http://example.org/ns/b2> <c2> .\n@base <foo/> .\n# In-scope base URI is http://example.org/ns/foo/ at this point\n<a3> <b3> <c3> .\n@prefix : <bar#> .\n:a4 :b4 :c4 .\n@prefix : <http://example.org/ns2#> .\n:a5 :b5 :c5 .\n"
/-- Expected result of `turtle-subm-27`, file `turtle-subm-27.nt`. -/
def ttl_turtle_subm_27_result : Text := cps! "<https://w3c.github.io/rdf-tests/rdf/rdf11/rdf-turtle/a1> <https://w3c.github.io/rdf-tests/rdf/rdf11/rdf-turtle/b1> <https://w3c.github.io/rdf-tests/rdf/rdf11/rdf-turtle/c1> .\n<http://example.org/ns/a2> <http://example.org/ns/b2> <http://example.org/ns/c2> .\n<http://example.org/ns/foo/a3> <http://example.org/ns/foo/b3> <http://example.org/ns/foo/c3> .\n<http://example.org/ns/foo/bar#a4> <http://example.org/ns/foo/bar#b4> <http://example.org/ns/foo/bar#c4> .\n<http://example.org/ns2#a5> <http://example.org/ns2#b5> <http://example.org/ns2#c5> .\n"

/-- W3C test `turtle-eval-lists-02` (TestTurtleEval), file `turtle-eval-lists-02.ttl`. -/
def ttl_turtle_eval_lists_02 : Text := cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n:s :p (1 \"2\" :o) .\n"
/-- Expected result of `turtle-eval-lists-02`, file `turtle-eval-lists-02.nt`. -/
def ttl_turtle_eval_lists_02_result : Text := cps! "<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> _:b1 .\n_:b1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:b1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> _:b2 .\n_:b2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"2\" .\n_:b2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> _:b3 .\n_:b3 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> <http://www.w3.org/2013/TurtleTests/o> .\n_:b3 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n"

/-- W3C test `repeated_semis_not_at_end` (TestTurtleEval), file `repeated_semis_not_at_end.ttl`. -/
def ttl_repeated_semis_not_at_end : Text := cps! "<http://a.example/s> <http://a.example/p1> <http://a.example/o1>;; .\n"
/-- Expected result of `repeated_semis_not_at_end`, file `repeated_semis_not_at_end.nt`. -/
def ttl_repeated_semis_not_at_end_result : Text := cps! "<http://a.example/s> <http://a.example/p1> <http://a.example/o1> .\n"

/-- W3C test `double_lower_case_e` (TestTurtleEval), file `double_lower_case_e.ttl`. -/
def ttl_double_lower_case_e : Text := cps! "<http://a.example/s> <http://a.example/p> 1e0 .\n"
/-- Expected result of `double_lower_case_e`, file `double_lower_case_e.nt`. -/
def ttl_double_lower_case_e_result : Text := cps! "<http://a.example/s> <http://a.example/p> \"1e0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n"

/-- W3C test `negative_numeric` (TestTurtleEval), file `negative_numeric.ttl`. -/
def ttl_negative_numeric : Text := cps! "<http://a.example/s> <http://a.example/p> -1 .\n"
/-- Expected result of `negative_numeric`, file `negative_numeric.nt`. -/
def ttl_negative_numeric_result : Text := cps! "<http://a.example/s> <http://a.example/p> \"-1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n"

/-- W3C test `numeric_with_leading_0` (TestTurtleEval), file `numeric_with_leading_0.ttl`. -/
def ttl_numeric_with_leading_0 : Text := cps! "<http://a.example/s> <http://a.example/p> 01 .\n"
/-- Expected result of `numeric_with_leading_0`, file `numeric_with_leading_0.nt`. -/
def ttl_numeric_with_leading_0_result : Text := cps! "<http://a.example/s> <http://a.example/p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n"

/-- W3C test `IRI-resolution-01` (TestTurtleEval), file `IRI-resolution-01.ttl`. -/
def ttl_IRI_resolution_01 : Text := cps! "@base <http://a/bb/ccc/d;p?q>.\n\n<urn:ex:s001> <urn:ex:p> <g:h>.\n<urn:ex:s002> <urn:ex:p> <g>.\n<urn:ex:s003> <urn:ex:p> <./g>.\n<urn:ex:s004> <urn:ex:p> <g/>.\n<urn:ex:s005> <urn:ex:p> </g>.\n<urn:ex:s006> <urn:ex:p> <//g>.\n<urn:ex:s007> <urn:ex:p> <?y>.\n<urn:ex:s008> <urn:ex:p> <g?y>.\n<urn:ex:s009> <urn:ex:p> <#s>.\n<urn:ex:s010> <urn:ex:p> <g#s>.\n<urn:ex:s011> <urn:ex:p> <g?y#s>.\n<urn:ex:s012> <urn:ex:p> <;x>.\n<urn:ex:s013> <urn:ex:p> <g;x>.\n<urn:ex:s014> <urn:ex:p> <g;x?y#s>.\n<urn:ex:s015> <urn:ex:p> <>.\n<urn:ex:s016> <urn:ex:p> <.>.\n<urn:ex:s017> <urn:ex:p> <./>.\n<urn:ex:s018> <urn:ex:p> <..>.\n<urn:ex:s019> <urn:ex:p> <../>.\n<urn:ex:s020> <urn:ex:p> <../g>.\n<urn:ex:s021> <urn:ex:p> <../..>.\n<urn:ex:s022> <urn:ex:p> <../../>.\n<urn:ex:s023> <urn:ex:p> <../../g>.\n\n<urn:ex:s024> <urn:ex:p> <../../../g>.\n<urn:ex:s025> <urn:ex:p> <../../../../g>.\n<urn:ex:s026> <urn:ex:p> </./g>.\n<urn:ex:s027> <urn:ex:p> </../g>.\n<urn:ex:s028> <urn:ex:p> <g.>.\n<urn:ex:s029> <urn:ex:p> <.g>.\n<urn:ex:s030> <urn:ex:p> <g..>.\n<urn:ex:s031> <urn:ex:p> <..g>.\n<urn:ex:s032> <urn:ex:p> <./../g>.\n<urn:ex:s033> <urn:ex:p> <./g/.>.\n<urn:ex:s034> <urn:ex:p> <g/./h>.\n<urn:ex:s035> <urn:ex:p> <g/../h>.\n<urn:ex:s036> <urn:ex:p> <g;x=1/./y>.\n<urn:ex:s037> <urn:ex:p> <g;x=1/../y>.\n<urn:ex:s038> <urn:ex:p> <g?y/./x>.\n<urn:ex:s039> <urn:ex:p> <g?y/../x>.\n<urn:ex:s040> <urn:ex:p> <g#s/./x>.\n<urn:ex:s041> <urn:ex:p> <g#s/../x>.\n\n## Two answers:\n## RDF 3986 section 5.2.2\n## Strict resolving: <http:g>\n## Non-strict resolving: <http://a/bb/ccc/g>\n\n## <urn:ex:s042> <urn:ex:p> <http:g>.\n"
/-- Expected result of `IRI-resolution-01`, file `IRI-resolution-01.nt`. -/
def ttl_IRI_resolution_01_result : Text := cps! "<urn:ex:s001> <urn:ex:p> <g:h> .\n<urn:ex:s002> <urn:ex:p> <http://a/bb/ccc/g> .\n<urn:ex:s003> <urn:ex:p> <http://a/bb/ccc/g> .\n<urn:ex:s004> <urn:ex:p> <http://a/bb/ccc/g/> .\n<urn:ex:s005> <urn:ex:p> <http://a/g> .\n<urn:ex:s006> <urn:ex:p> <http://g> .\n<urn:ex:s007> <urn:ex:p> <http://a/bb/ccc/d;p?y> .\n<urn:ex:s008> <urn:ex:p> <http://a/bb/ccc/g?y> .\n<urn:ex:s009> <urn:ex:p> <http://a/bb/ccc/d;p?q#s> .\n<urn:ex:s010> <urn:ex:p> <http://a/bb/ccc/g#s> .\n<urn:ex:s011> <urn:ex:p> <http://a/bb/ccc/g?y#s> .\n<urn:ex:s012> <urn:ex:p> <http://a/bb/ccc/;x> .\n<urn:ex:s013> <urn:ex:p> <http://a/bb/ccc/g;x> .\n<urn:ex:s014> <urn:ex:p> <http://a/bb/ccc/g;x?y#s> .\n<urn:ex:s015> <urn:ex:p> <http://a/bb/ccc/d;p?q> .\n<urn:ex:s016> <urn:ex:p> <http://a/bb/ccc/> .\n<urn:ex:s017> <urn:ex:p> <http://a/bb/ccc/> .\n<urn:ex:s018> <urn:ex:p> <http://a/bb/> .\n<urn:ex:s019> <urn:ex:p> <http://a/bb/> .\n<urn:ex:s020> <urn:ex:p> <http://a/bb/g> .\n<urn:ex:s021> <urn:ex:p> <http://a/> .\n<urn:ex:s022> <urn:ex:p> <http://a/> .\n<urn:ex:s023> <urn:ex:p> <http://a/g> .\n<urn:ex:s024> <urn:ex:p> <http://a/g> .\n<urn:ex:s025> <urn:ex:p> <http://a/g> .\n<urn:ex:s026> <urn:ex:p> <http://a/g> .\n<urn:ex:s027> <urn:ex:p> <http://a/g> .\n<urn:ex:s028> <urn:ex:p> <http://a/bb/ccc/g.> .\n<urn:ex:s029> <urn:ex:p> <http://a/bb/ccc/.g> .\n<urn:ex:s030> <urn:ex:p> <http://a/bb/ccc/g..> .\n<urn:ex:s031> <urn:ex:p> <http://a/bb/ccc/..g> .\n<urn:ex:s032> <urn:ex:p> <http://a/bb/g> .\n<urn:ex:s033> <urn:ex:p> <http://a/bb/ccc/g/> .\n<urn:ex:s034> <urn:ex:p> <http://a/bb/ccc/g/h> .\n<urn:ex:s035> <urn:ex:p> <http://a/bb/ccc/h> .\n<urn:ex:s036> <urn:ex:p> <http://a/bb/ccc/g;x=1/y> .\n<urn:ex:s037> <urn:ex:p> <http://a/bb/ccc/y> .\n<urn:ex:s038> <urn:ex:p> <http://a/bb/ccc/g?y/./x> .\n<urn:ex:s039> <urn:ex:p> <http://a/bb/ccc/g?y/../x> .\n<urn:ex:s040> <urn:ex:p> <http://a/bb/ccc/g#s/./x> .\n<urn:ex:s041> <urn:ex:p> <http://a/bb/ccc/g#s/../x> .\n"

/-- W3C test `turtle-syntax-bad-kw-04` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-kw-04.ttl`. -/
def ttl_turtle_syntax_bad_kw_04 : Text := cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\ntrue :p :o .\n"

/-- W3C test `turtle-syntax-bad-ln-dash-start` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-ln-dash-start.ttl`. -/
def ttl_turtle_syntax_bad_ln_dash_start : Text := cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n:s :p :-o .\n"

/-- W3C test `turtle-syntax-bad-ns-dot-end` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-ns-dot-end.ttl`. -/
def ttl_turtle_syntax_bad_ns_dot_end : Text := cps! "@prefix eg. : <http://www.w3.org/2013/TurtleTests/> .\neg.:s eg.:p eg.:o .\n"

/-- W3C test `turtle-syntax-bad-number-dot-in-anon` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-number-dot-in-anon.ttl`. -/
def ttl_turtle_syntax_bad_number_dot_in_anon : Text := cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n\n:s\n\t:p [\n\t\t:p1 27.\n\t] .\n"

/-- W3C test `turtle-syntax-bad-n3-extras-07` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-n3-extras-07.ttl`. -/
def ttl_turtle_syntax_bad_n3_extras_07 : Text := cps! "# @keywords is not Turtle\n@keywords a .\nx a Item .\n"

/-- W3C test `turtle-syntax-bad-prefix-01` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-prefix-01.ttl`. -/
def ttl_turtle_syntax_bad_prefix_01 : Text := cps! "# No prefix\n:s <http://www.w3.org/2013/TurtleTests/p> \"x\" .\n"

/-- W3C test `turtle-syntax-bad-string-04` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-string-04.ttl`. -/
def ttl_turtle_syntax_bad_string_04 : Text := cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n:s :p \"\"\"abc''' .\n"

/-- W3C test `turtle-syntax-bad-blank-label-dot-end` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-blank-label-dot-end.ttl`. -/
def ttl_turtle_syntax_bad_blank_label_dot_end : Text := cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n_:b1. :p :o .\n"

/-- W3C test `turtle-syntax-bad-base-02` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-base-02.ttl`. -/
def ttl_turtle_syntax_bad_base_02 : Text := cps! "# @base in wrong case.\n@BASE <http://www.w3.org/2013/TurtleTests/> .\n"

/-- W3C test `turtle-syntax-ns-dots` (TestTurtlePositiveSyntax), file `turtle-syntax-ns-dots.ttl`. -/
def ttl_turtle_syntax_ns_dots : Text := cps! "@prefix e.g: <http://www.w3.org/2013/TurtleTests/> .\ne.g:s e.g:p e.g:o .\n"

/-- W3C test `turtle-syntax-pname-esc-03` (TestTurtlePositiveSyntax), file `turtle-syntax-pname-esc-03.ttl`. -/
def ttl_turtle_syntax_pname_esc_03 : Text := cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n:xyz\\~ :abc\\.:  : .\n"

/-- W3C test `turtle-syntax-bnode-07` (TestTurtlePositiveSyntax), file `turtle-syntax-bnode-07.ttl`. -/
def ttl_turtle_syntax_bnode_07 : Text := cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n:s  :p _:a .\n_:a  :p :o .\n"

/-- W3C test `turtle-syntax-number-12` (TestTurtlePositiveSyntax), file `turtle-syntax-number-12.ttl`. -/
def ttl_turtle_syntax_number_12 : Text := cps! "PREFIX : <http://example/>\n\n:s :p -.2e3 .\n"

/-- W3C test `turtle-syntax-kw-03` (TestTurtlePositiveSyntax), file `turtle-syntax-kw-03.ttl`. -/
def ttl_turtle_syntax_kw_03 : Text := cps! "@prefix : <http://www.w3.org/2013/TurtleTests/> .\n:s a :C .\n"

/-- W3C test `turtle-syntax-bad-numeric-escape-01` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-numeric-escape-01.ttl`. -/
def ttl_turtle_syntax_bad_numeric_escape_01 : Text := cps! "<http://a.example/s> <http://a.example/p> \"\\ud800\" .\n"

/-- W3C test `turtle-syntax-bad-uri-escape-01` (TestTurtleNegativeSyntax), file `turtle-syntax-bad-uri-escape-01.ttl`. -/
def ttl_turtle_syntax_bad_uri_escape_01 : Text := cps! "# Bad IRI : good escape, bad character\n<http://www.w3.org/2013/TurtleTests/\\u0020> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n"

/-- W3C test `anonymous_blank_node_graph` (TestTrigEval), file `anonymous_blank_node_graph.trig`. -/
def tg_anonymous_blank_node_graph : Text := cps! "[] {<http://a.example/s> <http://a.example/p> <http://a.example/o> .}\n"
/-- Expected result of `anonymous_blank_node_graph`, file `labeled_blank_node_graph.nq`. -/
def tg_anonymous_blank_node_graph_result : Text := cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> _:b1 .\n"

/-- W3C test `labeled_blank_node_graph` (TestTrigEval), file `labeled_blank_node_graph.trig`. -/
def tg_labeled_blank_node_graph : Text := cps! "_:g {<http://a.example/s> <http://a.example/p> <http://a.example/o> .}\n"
/-- Expected result of `labeled_blank_node_graph`, file `labeled_blank_node_graph.nq`. -/
def tg_labeled_blank_node_graph_result : Text := cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> _:b1 .\n"

/-- W3C test `alternating_iri_graphs` (TestTrigEval), file `alternating_iri_graphs.trig`. -/
def tg_alternating_iri_graphs : Text := cps! "@prefix : <http://example/> .\n{:a :b :c.}\n:G {:a :b :d.}\n{:a :b :e.}\n:G {:a :b :f.}\n"
/-- Expected result of `alternating_iri_graphs`, file `alternating_iri_graphs.nq`. -/
def tg_alternating_iri_graphs_result : Text := cps! "<http://example/a> <http://example/b> <http://example/c> .\n<http://example/a> <http://example/b> <http://example/d> <http://example/G> .\n<http://example/a> <http://example/b> <http://example/e> .\n<http://example/a> <http://example/b> <http://example/f> <http://example/G> .\n"

/-- W3C test `alternating_bnode_graphs` (TestTrigEval), file `alternating_bnode_graphs.trig`. -/
def tg_alternating_bnode_graphs : Text := cps! "@prefix : <http://example/> .\n{:a :b :c.}\n_:G {:a :b :d.}\n{:a :b :e.}\n_:G {:a :b :f.}\n"
/-- Expected result of `alternating_bnode_graphs`, file `alternating_bnode_graphs.nq`. -/
def tg_alternating_bnode_graphs_result : Text := cps! "<http://example/a> <http://example/b> <http://example/c> .\n<http://example/a> <http://example/b> <http://example/d> _:G .\n<http://example/a> <http://example/b> <http://example/e> .\n<http://example/a> <http://example/b> <http://example/f> _:G .\n"

/-- W3C test `trig-eval-struct-01` (TestTrigEval), file `trig-eval-struct-01.trig`. -/
def tg_trig_eval_struct_01 : Text := cps! "{<http://example/s> <http://example/p> <http://example/o> .}\n<http://example/graph> {<http://example/s> <http://example/p> <http://example/o> .}\n"
/-- Expected result of `trig-eval-struct-01`, file `trig-eval-struct-01.nq`. -/
def tg_trig_eval_struct_01_result : Text := cps! "<http://example/s> <http://example/p> <http://example/o> .\n<http://example/s> <http://example/p> <http://example/o> <http://example/graph> .\n"

/-- W3C test `trig-eval-struct-02` (TestTrigEval), file `trig-eval-struct-02.trig`. -/
def tg_trig_eval_struct_02 : Text := cps! "{\n  <http://example/s> \n      <http://example/p1> <http://example/o1> ;\n      <http://example/p2> <http://example/o2> ; \n      .\n}\n\n<http://example/graph> {\n  <http://example/s> \n      <http://example/p1> <http://example/o1> ;\n      <http://example/p2> <http://example/o2> ; \n      .\n}\n"
/-- Expected result of `trig-eval-struct-02`, file `trig-eval-struct-02.nq`. -/
def tg_trig_eval_struct_02_result : Text := cps! "<http://example/s> <http://example/p1> <http://example/o1> .\n<http://example/s> <http://example/p2> <http://example/o2> .\n<http://example/s> <http://example/p1> <http://example/o1> <http://example/graph> .\n<http://example/s> <http://example/p2> <http://example/o2> <http://example/graph> .\n"

/-- W3C test `trig-kw-graph-01` (TestTrigPositiveSyntax), file `trig-kw-graph-01.trig`. -/
def tg_trig_kw_graph_01 : Text := cps! "# GRAPH tests\nPREFIX : <http://example/> \n\nGRAPH :g { :s :p :o }"

/-- W3C test `trig-kw-graph-02` (TestTrigPositiveSyntax), file `trig-kw-graph-02.trig`. -/
def tg_trig_kw_graph_02 : Text := cps! "# GRAPH tests\nPREFIX : <http://example/> \n\nGRAPH :g { :s :p :o . }\n"

/-- W3C test `trig-kw-graph-03` (TestTrigPositiveSyntax), file `trig-kw-graph-03.trig`. -/
def tg_trig_kw_graph_03 : Text := cps! "# GRAPH tests\nPREFIX : <http://example/> \n\nGRAPH :g { }"

/-- W3C test `trig-graph-bad-01` (TestTrigNegativeSyntax), file `trig-graph-bad-01.trig`. -/
def tg_trig_graph_bad_01 : Text := cps! "# GRAPH tests\nPREFIX : <http://example/> \n\n# GRAPH but no name - GRAPH is not used with the default graph\nGRAPH { :s :p :o }\n"

/-- W3C test `trig-graph-bad-02` (TestTrigNegativeSyntax), file `trig-graph-bad-02.trig`. -/
def tg_trig_graph_bad_02 : Text := cps! "# GRAPH tests\nPREFIX : <http://example/> \n\n# GRAPH not followed by DOT\nGRAPH :g1 { :s :p :o } .\nGRAPH :g2 { :s :p :o } .\n"

/-- W3C test `trig-syntax-bad-struct-02` (TestTrigNegativeSyntax), file `trig-syntax-bad-struct-02.trig`. -/
def tg_trig_syntax_bad_struct_02 : Text := cps! "# TriG is not N3\n<http://example/s> = <http://example/o> .\n"

/-- W3C test `trig-turtle-bad-01` (TestTrigNegativeSyntax), file `trig-turtle-bad-01.trig`. -/
def tg_trig_turtle_bad_01 : Text := cps! "# Turtle is TriG\n\n# Trailing dot required in Turtle block.\n\n:s :p :o  \n"

/-- W3C test `trig-syntax-bad-base-04` (TestTrigNegativeSyntax), file `trig-syntax-bad-base-04.trig`. -/
def tg_trig_syntax_bad_base_04 : Text := cps! "# @base inside graph\n{\n  @base <http://example/> .\n}"

/-- W3C test `trig-syntax-bad-prefix-06` (TestTrigNegativeSyntax), file `trig-syntax-bad-prefix-06.trig`. -/
def tg_trig_syntax_bad_prefix_06 : Text := cps! "# @prefix inside graph\n{\n  @prefix ex: <http://example/> .\n}\n"

/-- W3C test `trig-syntax-struct-06` (TestTrigPositiveSyntax), file `trig-syntax-struct-06.trig`. -/
def tg_trig_syntax_struct_06 : Text := cps! "# No DOT\n{<http://example/s> <http://example/p> <http://example/o>}\n"

/-- W3C test `trig-turtle-01` (TestTrigPositiveSyntax), file `trig-turtle-01.trig`. -/
def tg_trig_turtle_01 : Text := cps! "# Turtle is TriG\nPREFIX : <http://example/> \n\n:s :p :o ;\n   :q 123 , 456 .\n\n:s1 :p1 \"more\" .\n\n"

/-- W3C test `trig-turtle-02` (TestTrigPositiveSyntax), file `trig-turtle-02.trig`. -/
def tg_trig_turtle_02 : Text := cps! "# Turtle is TriG\nPREFIX : <http://example/>\n\n:s :p :o ;\n   :q 123 , 456 .\n\nPREFIX : <http://example/ns#>\n\n:s :p :o .\n"


/-! ## Checks -/

section Checks

/-- N-Triples positive syntax tests (manifest: accepted). -/
theorem ntriples_positive :
    [nt_nt_syntax_uri_01, nt_nt_syntax_string_01, nt_nt_syntax_bnode_01, nt_nt_syntax_datatypes_01,
     nt_comment_following_triple, nt_minimal_whitespace, nt_langtagged_string,
     nt_lantag_with_subtag, nt_literal_with_UTF8_boundaries].all ntAccepts = true := by
  decide +kernel

/-- N-Triples negative syntax tests (manifest: rejected): a comma, a bad language tag, a bad
string escape, a space in an IRI, mismatched quotes, a bare number, `@prefix`, a relative IRI,
a long string. -/
theorem ntriples_negative :
    [nt_nt_syntax_bad_struct_01, nt_nt_syntax_bad_lang_01, nt_nt_syntax_bad_esc_01,
     nt_nt_syntax_bad_uri_01, nt_nt_syntax_bad_string_01, nt_nt_syntax_bad_num_01,
     nt_nt_syntax_bad_prefix_01, nt_nt_syntax_bad_uri_06, nt_nt_syntax_bad_string_05].all
      (fun d => !ntAccepts d) = true := by
  decide +kernel

/-- N-Quads positive and negative syntax tests. -/
theorem nquads_tests :
    [nq_nq_syntax_uri_01, nq_nq_syntax_bnode_01, nq_nq_syntax_bnode_02].all nqAccepts = true ∧
    [nq_nq_syntax_bad_literal_01, nq_nq_syntax_bad_literal_02, nq_nq_syntax_bad_uri_01,
     nq_nq_syntax_bad_quint_01].all (fun d => !nqAccepts d) = true := by
  decide +kernel

/-- Turtle evaluation tests, part 1: IRIs, keywords, numbers, collections. -/
theorem turtle_eval_1 :
    ttlEval "IRI_subject.ttl" ttl_IRI_subject ttl_IRI_subject_result = true ∧
    ttlEval "IRI_with_four_digit_numeric_escape.ttl" ttl_IRI_with_four_digit_numeric_escape ttl_IRI_with_four_digit_numeric_escape_result = true ∧
    ttlEval "bareword_a_predicate.ttl" ttl_bareword_a_predicate ttl_bareword_a_predicate_result = true ∧
    ttlEval "bareword_decimal.ttl" ttl_bareword_decimal ttl_bareword_decimal_result = true ∧
    ttlEval "bareword_double.ttl" ttl_bareword_double ttl_bareword_double_result = true ∧
    ttlEval "collection_object.ttl" ttl_collection_object ttl_collection_object_result = true ∧
    ttlEval "nested_collection.ttl" ttl_nested_collection ttl_nested_collection_result = true ∧
    ttlEval "turtle-eval-lists-02.ttl" ttl_turtle_eval_lists_02 ttl_turtle_eval_lists_02_result = true := by
  decide +kernel

/-- Turtle evaluation tests, part 2: base and prefix directives, strings, blank node labels,
predicate lists, numbers. -/
theorem turtle_eval_2 :
    ttlEval "old_style_base.ttl" ttl_old_style_base ttl_old_style_base_result = true ∧
    ttlEval "SPARQL_style_prefix.ttl" ttl_SPARQL_style_prefix ttl_SPARQL_style_prefix_result = true ∧
    ttlEval "LITERAL_LONG2_with_REVERSE_SOLIDUS.ttl" ttl_LITERAL_LONG2_with_REVERSE_SOLIDUS ttl_LITERAL_LONG2_with_REVERSE_SOLIDUS_result = true ∧
    ttlEval "literal_with_escaped_BACKSPACE.ttl" ttl_literal_with_escaped_BACKSPACE ttl_literal_with_escaped_BACKSPACE_result = true ∧
    ttlEval "labeled_blank_node_with_non_leading_extras.ttl" ttl_labeled_blank_node_with_non_leading_extras ttl_labeled_blank_node_with_non_leading_extras_result = true ∧
    ttlEval "repeated_semis_not_at_end.ttl" ttl_repeated_semis_not_at_end ttl_repeated_semis_not_at_end_result = true ∧
    ttlEval "double_lower_case_e.ttl" ttl_double_lower_case_e ttl_double_lower_case_e_result = true ∧
    ttlEval "negative_numeric.ttl" ttl_negative_numeric ttl_negative_numeric_result = true ∧
    ttlEval "numeric_with_leading_0.ttl" ttl_numeric_with_leading_0 ttl_numeric_with_leading_0_result = true := by
  decide +kernel

/-- Turtle evaluation test `turtle-subm-27`: relative IRIs before any `@base` resolve against the
URL of the document (RFC 3986 §5.1.3), and each `@base` is resolved against the previous one. -/
theorem turtle_eval_subm_27 :
    ttlEval "turtle-subm-27.ttl" ttl_turtle_subm_27 ttl_turtle_subm_27_result = true := by
  decide +kernel

/-- Turtle evaluation test `IRI-resolution-01`: 41 relative references resolved by RFC 3986
§5.2 (dot segments, queries, fragments, empty references). -/
theorem turtle_eval_iri_resolution_01 :
    ttlEval "IRI-resolution-01.ttl" ttl_IRI_resolution_01 ttl_IRI_resolution_01_result = true := by
  decide +kernel

/-- Turtle negative syntax tests (manifest: rejected). -/
theorem turtle_negative :
    [("turtle-syntax-bad-kw-04.ttl", ttl_turtle_syntax_bad_kw_04),
     ("turtle-syntax-bad-ln-dash-start.ttl", ttl_turtle_syntax_bad_ln_dash_start),
     ("turtle-syntax-bad-ns-dot-end.ttl", ttl_turtle_syntax_bad_ns_dot_end),
     ("turtle-syntax-bad-number-dot-in-anon.ttl", ttl_turtle_syntax_bad_number_dot_in_anon),
     ("turtle-syntax-bad-n3-extras-07.ttl", ttl_turtle_syntax_bad_n3_extras_07),
     ("turtle-syntax-bad-prefix-01.ttl", ttl_turtle_syntax_bad_prefix_01),
     ("turtle-syntax-bad-string-04.ttl", ttl_turtle_syntax_bad_string_04),
     ("turtle-syntax-bad-blank-label-dot-end.ttl", ttl_turtle_syntax_bad_blank_label_dot_end),
     ("turtle-syntax-bad-base-02.ttl", ttl_turtle_syntax_bad_base_02)].all
      (fun p => !ttlAccepts p.1 p.2) = true := by
  decide +kernel

/-- Turtle positive syntax tests (manifest: accepted). -/
theorem turtle_positive :
    [("turtle-syntax-ns-dots.ttl", ttl_turtle_syntax_ns_dots),
     ("turtle-syntax-pname-esc-03.ttl", ttl_turtle_syntax_pname_esc_03),
     ("turtle-syntax-bnode-07.ttl", ttl_turtle_syntax_bnode_07),
     ("turtle-syntax-number-12.ttl", ttl_turtle_syntax_number_12),
     ("turtle-syntax-kw-03.ttl", ttl_turtle_syntax_kw_03)].all
      (fun p => ttlAccepts p.1 p.2) = true := by
  decide +kernel

/-- TriG evaluation tests: graph statements labelled by IRIs and blank nodes, alternating
default and named graphs, the optional final `.` of a triples block. -/
theorem trig_eval :
    tgEval "anonymous_blank_node_graph.trig" tg_anonymous_blank_node_graph tg_anonymous_blank_node_graph_result = true ∧
    tgEval "labeled_blank_node_graph.trig" tg_labeled_blank_node_graph tg_labeled_blank_node_graph_result = true ∧
    tgEval "alternating_iri_graphs.trig" tg_alternating_iri_graphs tg_alternating_iri_graphs_result = true ∧
    tgEval "alternating_bnode_graphs.trig" tg_alternating_bnode_graphs tg_alternating_bnode_graphs_result = true ∧
    tgEval "trig-eval-struct-01.trig" tg_trig_eval_struct_01 tg_trig_eval_struct_01_result = true ∧
    tgEval "trig-eval-struct-02.trig" tg_trig_eval_struct_02 tg_trig_eval_struct_02_result = true := by
  decide +kernel

/-- TriG positive and negative syntax tests: the `GRAPH` keyword, no `.` after a graph, no
directives inside a graph, Turtle needs its final `.`. -/
theorem trig_syntax :
    [("trig-kw-graph-01.trig", tg_trig_kw_graph_01), ("trig-kw-graph-02.trig", tg_trig_kw_graph_02),
     ("trig-kw-graph-03.trig", tg_trig_kw_graph_03), ("trig-syntax-struct-06.trig", tg_trig_syntax_struct_06),
     ("trig-turtle-01.trig", tg_trig_turtle_01), ("trig-turtle-02.trig", tg_trig_turtle_02)].all
      (fun p => tgAccepts p.1 p.2) = true ∧
    [("trig-graph-bad-01.trig", tg_trig_graph_bad_01), ("trig-graph-bad-02.trig", tg_trig_graph_bad_02),
     ("trig-syntax-bad-struct-02.trig", tg_trig_syntax_bad_struct_02),
     ("trig-turtle-bad-01.trig", tg_trig_turtle_bad_01),
     ("trig-syntax-bad-base-04.trig", tg_trig_syntax_bad_base_04),
     ("trig-syntax-bad-prefix-06.trig", tg_trig_syntax_bad_prefix_06)].all
      (fun p => !tgAccepts p.1 p.2) = true := by
  decide +kernel

/-! ### Where the printed 1.1 grammars and the test suite disagree -/

/-- RDF 1.1 erratum 30 (Observation TTL-7, review NSYN-9): `nt-syntax-bad-bnode-01` (`_::a`)
and `nt-syntax-bad-bnode-02` (`_:abc:def`) are negative tests in the suite ("Colon in bnode
label not allowed"), but the printed N-Triples and N-Quads grammars (`PN_CHARS_U` with `':'`)
accept them; so does this translation. -/
theorem bnode_colon_tests_accepted_by_grammar :
    ntAccepts nt_nt_syntax_bad_bnode_01 = true ∧ ntAccepts nt_nt_syntax_bad_bnode_02 = true ∧
    nqAccepts nt_nt_syntax_bad_bnode_01 = true ∧ nqAccepts nt_nt_syntax_bad_bnode_02 = true := by
  decide +kernel

/-- Observation TTL-5 (review NSYN-7): the suite has negative tests for numeric escapes that
decode to a surrogate (`turtle-syntax-bad-numeric-escape-01`, `"\ud800"`) and to a character the
unescaped IRIREF forbids (`turtle-syntax-bad-uri-escape-01`, ` `).  The 1.1 text states no
such restriction; this translation, following the text, accepts both. -/
theorem escape_tests_accepted_by_text :
    ttlAccepts "turtle-syntax-bad-numeric-escape-01.ttl" ttl_turtle_syntax_bad_numeric_escape_01 = true ∧
    ttlAccepts "turtle-syntax-bad-uri-escape-01.ttl" ttl_turtle_syntax_bad_uri_escape_01 = true := by
  decide +kernel

/-- TriG Appendix A (non-normative) "No support for optional = graph naming operator or optional
"." after each graph": both forms are rejected. -/
theorem trig_appendixA_forms :
    TriG.conforms (cps! "<http://a/g> = { <http://a/s> <http://a/p> <http://a/o> }") = false ∧
    TriG.conforms (cps! "<http://a/g> { <http://a/s> <http://a/p> <http://a/o> } .") = false := by
  decide +kernel

end Checks

end Owl2Verify.SemWeb.Full.TurtleFamily.TestSuite
