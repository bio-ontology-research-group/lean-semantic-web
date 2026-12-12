import Owl2Verify.SemWeb.Full.Rdf12Syntax.NTriples

/-!
# RDF 1.2 test suite sample: N-Triples and N-Quads (syntax and canonicalisation)

Test cases of the W3C RDF 1.2 test suite (https://github.com/w3c/rdf-tests, directories
rdf/rdf12/...), downloaded and transcribed literally by a script (input files, and expected output
files of evaluation and canonicalisation tests).  Each theorem states the manifest's expected
outcome: positive syntax tests are in the language, negative ones are not; evaluation tests give
a graph (dataset) isomorphic to the expected N-Triples (N-Quads) file; canonicalisation tests give
exactly the expected file.  Base IRI: the URL of the test file.  The whole suites were also run
outside the repository (see the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.SuiteNTriples

open Owl2Verify.SemWeb.Full.Rdf12Syntax

/-! ### rdf-n-triples/syntax (20 of 34 cases) -/

def ntriples12_01 : Text := cps! "<http://example/a> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `ntriples12-01` (TestNTriplesPositiveSyntax). -/
theorem t_ntriples12_01 : NTriples.conforms testParams ntriples12_01 = true := by decide +kernel

def ntriples12_02 : Text := cps! "<http://example/s><http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies><<(<http://example/s2><http://example/p2><http://example/o2>)>>.\n"

/-- `ntriples12-02` (TestNTriplesPositiveSyntax). -/
theorem t_ntriples12_02 : NTriples.conforms testParams ntriples12_02 = true := by decide +kernel

def ntriples12_03 : Text := cps! "<http://example/s><http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies><<(<http://example/s2><http://example/q2><<(<http://example/s3><http://example/p3><http://example/o3>)>>)>>."

/-- `ntriples12-03` (TestNTriplesPositiveSyntax). -/
theorem t_ntriples12_03 : NTriples.conforms testParams ntriples12_03 = true := by decide +kernel

def ntriples12_bnode_1 : Text := cps! "_:b0 <http://example/p> <http://example/o> .\n_:b1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:b0 <http://example/p> <http://example/o> )>> .\n"

/-- `ntriples12-bnode-1` (TestNTriplesPositiveSyntax). -/
theorem t_ntriples12_bnode_1 : NTriples.conforms testParams ntriples12_bnode_1 = true := by decide +kernel

def ntriples12_nested_1 : Text := cps! "<http://example/s> <http://example/p> <http://example/o> .\n<http://example/a> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s1> <http://example/p1> <http://example/o1> )>> .\n<http://example/r> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/23> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s3> <http://example/p3> <http://example/o3> )>> )>> .\n"

/-- `ntriples12-nested-1` (TestNTriplesPositiveSyntax). -/
theorem t_ntriples12_nested_1 : NTriples.conforms testParams ntriples12_nested_1 = true := by decide +kernel

def ntriples_langdir_1 : Text := cps! "<http://example/a> <http://example/b> \"Hello\"@en--ltr .\n"

/-- `ntriples-langdir-1` (TestNTriplesPositiveSyntax). -/
theorem t_ntriples_langdir_1 : NTriples.conforms testParams ntriples_langdir_1 = true := by decide +kernel

def ntriples_langdir_2 : Text := cps! "<http://example/a> <http://example/b> \"Hello\"@en--rtl .\n"

/-- `ntriples-langdir-2` (TestNTriplesPositiveSyntax). -/
theorem t_ntriples_langdir_2 : NTriples.conforms testParams ntriples_langdir_2 = true := by decide +kernel

def ntriples_version_1 : Text := cps! "VERSION \"1.2\"\n<http://example/a> <http://example/b> \"Hello\"@en--ltr .\n"

/-- `ntriples-version-1` (TestNTriplesPositiveSyntax). -/
theorem t_ntriples_version_1 : NTriples.conforms testParams ntriples_version_1 = true := by decide +kernel

def ntriples12_bad_01 : Text := cps! "<http://example/a> <<( <http://example/s> <http://example/p> <http://example/o> )>>  <http://example/z> .\n"

/-- `ntriples12-bad-01` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples12_bad_01 : NTriples.conforms testParams ntriples12_bad_01 = false := by decide +kernel

def ntriples12_bad_02 : Text := cps! "<http://example/q> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( \"XYZ\" <http://example/p> <http://example/o> )>> .\n"

/-- `ntriples12-bad-02` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples12_bad_02 : NTriples.conforms testParams ntriples12_bad_02 = false := by decide +kernel

def ntriples12_bad_03 : Text := cps! "<http://example/q> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> \"XYZ\" <http://example/o> )>> .\n"

/-- `ntriples12-bad-03` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples12_bad_03 : NTriples.conforms testParams ntriples12_bad_03 = false := by decide +kernel

def ntriples12_bad_04 : Text := cps! "<http://example/q> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> << <http://example/s> _:label <http://example/o> >> .\n"

/-- `ntriples12-bad-04` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples12_bad_04 : NTriples.conforms testParams ntriples12_bad_04 = false := by decide +kernel

def ntriples12_bad_05 : Text := cps! "<http://example/a> <<( <http://example/s> <http://example/p>  <http://example/o> )>> <http://example/z> .\n"

/-- `ntriples12-bad-05` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples12_bad_05 : NTriples.conforms testParams ntriples12_bad_05 = false := by decide +kernel

def ntriples12_bad_06 : Text := cps! "<<( \"XYZ\" <http://example/p> <http://example/o> )>> <http://example/q> <http://example/z> .\n"

/-- `ntriples12-bad-06` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples12_bad_06 : NTriples.conforms testParams ntriples12_bad_06 = false := by decide +kernel

def ntriples12_bad_07 : Text := cps! "<<( <http://example/s> \"XYZ\" <http://example/o> )>> <http://example/q> <http://example/z> .\n"

/-- `ntriples12-bad-07` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples12_bad_07 : NTriples.conforms testParams ntriples12_bad_07 = false := by decide +kernel

def ntriples12_bad_08 : Text := cps! "<<( <http://example/s> _:label <http://example/o> )>> <http://example/q> <http://example/z> .\n"

/-- `ntriples12-bad-08` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples12_bad_08 : NTriples.conforms testParams ntriples12_bad_08 = false := by decide +kernel

def ntriples_langdir_bad_2 : Text := cps! "<http://example/a> <http://example/b> \"Hello\"@en--LTR .\n"

/-- `ntriples-langdir-bad-2` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples_langdir_bad_2 : NTriples.conforms testParams ntriples_langdir_bad_2 = false := by decide +kernel

def ntriples_langdir_bad_3 : Text := cps! "<http://example/a> <http://example/b> \"Hello\"^^<http://www.w3.org/1999/02/22-rdf-syntax-ns#langString> .\n"

/-- `ntriples-langdir-bad-3` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples_langdir_bad_3 : NTriples.conforms testParams ntriples_langdir_bad_3 = false := by decide +kernel

def ntriples_langdir_bad_4 : Text := cps! "<http://example/a> <http://example/b> \"Hello\"@cantbethislong .\n"

/-- `ntriples-langdir-bad-4` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples_langdir_bad_4 : NTriples.conforms testParams ntriples_langdir_bad_4 = false := by decide +kernel

def ntriples_version_bad_1 : Text := cps! "version \"1.2\"\n<http://example/a> <http://example/b> \"Hello\"@en--ltr .\n"

/-- `ntriples-version-bad-1` (TestNTriplesNegativeSyntax). -/
theorem t_ntriples_version_bad_1 : NTriples.conforms testParams ntriples_version_bad_1 = false := by decide +kernel

/-! ### rdf-n-quads/syntax (6 of 31 cases) -/

def nquads12_01 : Text := cps! "<http://example/a> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> <http://example/g> .\n"

/-- `nquads12-01` (TestNQuadsPositiveSyntax). -/
theorem t_nquads12_01 : NTriples.conformsQuads testParams nquads12_01 = true := by decide +kernel

def nquads12_02 : Text := cps! "<http://example/s><http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies><<(<http://example/s2><http://example/p2><http://example/o2>)>><http://example/g>.\n"

/-- `nquads12-02` (TestNQuadsPositiveSyntax). -/
theorem t_nquads12_02 : NTriples.conformsQuads testParams nquads12_02 = true := by decide +kernel

def nquads12_03 : Text := cps! "<http://example/s><http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies><<(<http://example/s2><http://example/q2><<(<http://example/s3><http://example/p3><http://example/o3>)>>)>><http://example/g>."

/-- `nquads12-03` (TestNQuadsPositiveSyntax). -/
theorem t_nquads12_03 : NTriples.conformsQuads testParams nquads12_03 = true := by decide +kernel

def nquads12_bad_01 : Text := cps! "<http://example/a> << <http://example/s> <http://example/p>  <http://example/o> >>  <http://example/z> <http://example/g> .\n"

/-- `nquads12-bad-01` (TestNQuadsNegativeSyntax). -/
theorem t_nquads12_bad_01 : NTriples.conformsQuads testParams nquads12_bad_01 = false := by decide +kernel

def nquads12_bad_02 : Text := cps! "<http://example/q> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( \"XYZ\" <http://example/p> <http://example/o> )>> <http://example/g> .\n"

/-- `nquads12-bad-02` (TestNQuadsNegativeSyntax). -/
theorem t_nquads12_bad_02 : NTriples.conformsQuads testParams nquads12_bad_02 = false := by decide +kernel

def nquads12_bad_03 : Text := cps! "<http://example/q> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> \"XYZ\" <http://example/o> )>> <http://example/g> .\n"

/-- `nquads12-bad-03` (TestNQuadsNegativeSyntax). -/
theorem t_nquads12_bad_03 : NTriples.conformsQuads testParams nquads12_bad_03 = false := by decide +kernel

/-! ### rdf-n-triples/c14n (6 of 41 cases) -/

def dirlangtagged_string : Text := cps! "<http://a.example/s> <http://a.example/p> \"chat\"@EN-GB--ltr .\n"

def dirlangtagged_string_out : Text := cps! "<http://a.example/s> <http://a.example/p> \"chat\"@en-gb--ltr .\n"

/-- `dirlangtagged_string` (TestNTriplesPositiveC14N). -/
theorem t_dirlangtagged_string : NTriples.canonicalize testParams false dirlangtagged_string = some dirlangtagged_string_out := by decide +kernel

def literal_all_controls : Text := cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\u0008\\t\\u000B\\u000C\\u000E\\u000F\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\\u0018\\u0019\\u001A\\u001B\\u001C\\u001D\\u001E\\u001F\" .\n"

def literal_all_controls_out : Text := cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\b\\t\\u000B\\f\\u000E\\u000F\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\\u0018\\u0019\\u001A\\u001B\\u001C\\u001D\\u001E\\u001F\" .\n"

/-- `literal_all_controls` (TestNTriplesPositiveC14N). -/
theorem t_literal_all_controls : NTriples.canonicalize testParams false literal_all_controls = some literal_all_controls_out := by decide +kernel

def literal_with_numeric_escape8 : Text := cps! "<http://a.example/s> <http://a.example/p> \"\\U0000006F\" .\n<http://a.example/s> <http://a.example/p> \"\\U0000000e\" .\n"

def literal_with_numeric_escape8_out : Text := cps! "<http://a.example/s> <http://a.example/p> \"o\" .\n<http://a.example/s> <http://a.example/p> \"\\u000E\" .\n"

/-- `literal_with_numeric_escape8` (TestNTriplesPositiveC14N). -/
theorem t_literal_with_numeric_escape8 : NTriples.canonicalize testParams false literal_with_numeric_escape8 = some literal_with_numeric_escape8_out := by decide +kernel

def literal_with_string_dt : Text := cps! "<http://example/s> <http://example/p> \"foo\"^^<http://www.w3.org/2001/XMLSchema#string> .\n"

def literal_with_string_dt_out : Text := cps! "<http://example/s> <http://example/p> \"foo\" .\n"

/-- `literal_with_string_dt` (TestNTriplesPositiveC14N). -/
theorem t_literal_with_string_dt : NTriples.canonicalize testParams false literal_with_string_dt = some literal_with_string_dt_out := by decide +kernel

def extra_whitespace_01 : Text := cps! "<http://example/s>  <http://example/p>  <http://example/o>  .  \n"

def extra_whitespace_01_out : Text := cps! "<http://example/s> <http://example/p> <http://example/o> .\n"

/-- `extra_whitespace-01` (TestNTriplesPositiveC14N). -/
theorem t_extra_whitespace_01 : NTriples.canonicalize testParams false extra_whitespace_01 = some extra_whitespace_01_out := by decide +kernel

def triple_term_01 : Text := cps! "<http://example.com/s> <http://example.com/p> <<(<http://example.com/s1><http://example.com/p1><http://example.com/o1>)>>.\n"

def triple_term_01_out : Text := cps! "<http://example.com/s> <http://example.com/p> <<( <http://example.com/s1> <http://example.com/p1> <http://example.com/o1> )>> .\n"

/-- `triple-term-01` (TestNTriplesPositiveC14N). -/
theorem t_triple_term_01 : NTriples.canonicalize testParams false triple_term_01 = some triple_term_01_out := by decide +kernel

/-! ### rdf-n-quads/c14n (3 of 41 cases) -/

def nq_dirlangtagged_string : Text := cps! "<http://a.example/s> <http://a.example/p> \"chat\"@EN-GB--ltr <http://example/g> .\n"

def nq_dirlangtagged_string_out : Text := cps! "<http://a.example/s> <http://a.example/p> \"chat\"@en-gb--ltr <http://example/g> .\n"

/-- `dirlangtagged_string` (TestNQuadsPositiveC14N). -/
theorem t_nq_dirlangtagged_string : NTriples.canonicalize testParams true nq_dirlangtagged_string = some nq_dirlangtagged_string_out := by decide +kernel

def nq_literal_all_controls : Text := cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\u0008\\t\\u000B\\u000C\\u000E\\u000F\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\\u0018\\u0019\\u001A\\u001B\\u001C\\u001D\\u001E\\u001F\" <http://example/g> .\n"

def nq_literal_all_controls_out : Text := cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\b\\t\\u000B\\f\\u000E\\u000F\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\\u0018\\u0019\\u001A\\u001B\\u001C\\u001D\\u001E\\u001F\" <http://example/g> .\n"

/-- `literal_all_controls` (TestNQuadsPositiveC14N). -/
theorem t_nq_literal_all_controls : NTriples.canonicalize testParams true nq_literal_all_controls = some nq_literal_all_controls_out := by decide +kernel

def nq_literal_with_numeric_escape8 : Text := cps! "<http://a.example/s> <http://a.example/p> \"\\U0000006F\" <http://example/g> .\n"

def nq_literal_with_numeric_escape8_out : Text := cps! "<http://a.example/s> <http://a.example/p> \"o\" <http://example/g> .\n"

/-- `literal_with_numeric_escape8` (TestNQuadsPositiveC14N). -/
theorem t_nq_literal_with_numeric_escape8 : NTriples.canonicalize testParams true nq_literal_with_numeric_escape8 = some nq_literal_with_numeric_escape8_out := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdf12Syntax.SuiteNTriples
