import Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleEval
import Owl2Verify.SemWeb.Full.Rdf12Syntax.NTriples

/-!
# RDF 1.2 test suite sample: Turtle and TriG (syntax and evaluation)

Test cases of the W3C RDF 1.2 test suite (https://github.com/w3c/rdf-tests, directories
rdf/rdf12/...), downloaded and transcribed literally by a script (input files, and expected output
files of evaluation and canonicalisation tests).  Each theorem states the manifest's expected
outcome: positive syntax tests are in the language, negative ones are not; evaluation tests give
a graph (dataset) isomorphic to the expected N-Triples (N-Quads) file; canonicalisation tests give
exactly the expected file.  Base IRI: the URL of the test file.  The whole suites were also run
outside the repository (see the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.SuiteTurtle

open Owl2Verify.SemWeb.Full.Rdf12Syntax

def evalT (base d out : Text) : Bool :=
  match TurtleEval.parseTurtle (testParamsBase base) d, NTriples.parse testParams out with
  | .ok a, .ok b => isoTriples a b
  | _, _ => false

def evalQ (base d out : Text) : Bool :=
  match TurtleEval.parseTrig (testParamsBase base) d, NTriples.parseQuads testParams out with
  | .ok a, .ok b => isoQuads a b
  | _, _ => false

/-! ### rdf-turtle/syntax (19 of 77 cases) -/

def turtle12_1 : Text := cps! "PREFIX : <http://example/>\n\n:s :p :o .\n<<:s :p :o>> :q 123 .\n"

/-- `turtle12-1` (TestTurtlePositiveSyntax). -/
theorem t_turtle12_1 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-basic-01.ttl")) turtle12_1 = true := by decide +kernel

def turtle12_2 : Text := cps! "PREFIX : <http://example/>\n\n:s :p :o .\n:x :p <<:s :p :o>> .\n"

/-- `turtle12-2` (TestTurtlePositiveSyntax). -/
theorem t_turtle12_2 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-basic-02.ttl")) turtle12_2 = true := by decide +kernel

def turtle12_3 : Text := cps! "PREFIX : <http://example/>\n\n:s :p <<(:s :p :o )>> ."

/-- `turtle12-3` (TestTurtlePositiveSyntax). -/
theorem t_turtle12_3 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-basic-03.ttl")) turtle12_3 = true := by decide +kernel

def turtle12_4 : Text := cps! "PREFIX : <http://example/>\n\n:s :p :o .\n<<:s :p :o>> .\n"

/-- `turtle12-4` (TestTurtlePositiveSyntax). -/
theorem t_turtle12_4 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-basic-04.ttl")) turtle12_4 = true := by decide +kernel

def turtle12_5 : Text := cps! "PREFIX : <http://example/>\n\n:s1 :p \"abc\" .\n<<:s1 :p \"abc\">> .\n"

/-- `turtle12-5` (TestTurtlePositiveSyntax). -/
theorem t_turtle12_5 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-basic-05.ttl")) turtle12_5 = true := by decide +kernel

def turtle12_6 : Text := cps! "PREFIX : <http://example/>\n\n:s1 :p true .\n<<:s1 :p true>> .\n"

/-- `turtle12-6` (TestTurtlePositiveSyntax). -/
theorem t_turtle12_6 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-basic-06.ttl")) turtle12_6 = true := by decide +kernel

def turtle12_7 : Text := cps! "PREFIX : <http://example/>\n\n:s :p <<( :x :q \"abc\" )>> .\n"

/-- `turtle12-7` (TestTurtlePositiveSyntax). -/
theorem t_turtle12_7 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-basic-07.ttl")) turtle12_7 = true := by decide +kernel

def turtle12_bad_1 : Text := cps! "PREFIX : <http://example/>\n\n:s :p :o .\n:x <<:s :p :o>> 123 .\n"

/-- `turtle12-bad-1` (TestTurtleNegativeSyntax). -/
theorem t_turtle12_bad_1 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-bad-01.ttl")) turtle12_bad_1 = false := by decide +kernel

def turtle12_bad_2 : Text := cps! "PREFIX : <http://example/>\n\n:s :p :o .\n<<3 :p :o >> :q :z .\n"

/-- `turtle12-bad-2` (TestTurtleNegativeSyntax). -/
theorem t_turtle12_bad_2 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-bad-02.ttl")) turtle12_bad_2 = false := by decide +kernel

def turtle12_bad_3 : Text := cps! "PREFIX : <http://example/>\n\n<<:s [] :o>> :q 123 .\n"

/-- `turtle12-bad-3` (TestTurtleNegativeSyntax). -/
theorem t_turtle12_bad_3 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-bad-03.ttl")) turtle12_bad_3 = false := by decide +kernel

def turtle12_bad_4 : Text := cps! "PREFIX : <http://example/>\n\n:s :p << :p :r >> .\n"

/-- `turtle12-bad-4` (TestTurtleNegativeSyntax). -/
theorem t_turtle12_bad_4 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-bad-04.ttl")) turtle12_bad_4 = false := by decide +kernel

def turtle12_bad_5 : Text := cps! "PREFIX : <http://example/>\n\n:s :p << :g :s :p :o >> .\n"

/-- `turtle12-bad-5` (TestTurtleNegativeSyntax). -/
theorem t_turtle12_bad_5 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-bad-05.ttl")) turtle12_bad_5 = false := by decide +kernel

def turtle12_bad_6 : Text := cps! "PREFIX : <http://example/>\n\n:s :p (\"abc\") .\n<<:s :p (\"abc\") >> :q 123 .\n"

/-- `turtle12-bad-6` (TestTurtleNegativeSyntax). -/
theorem t_turtle12_bad_6 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-bad-06.ttl")) turtle12_bad_6 = false := by decide +kernel

def turtle12_bad_7 : Text := cps! "PREFIX : <http://example/>\n\n<<:s :p [ :p1 :o1 ]  >> :q 123 .\n"

/-- `turtle12-bad-7` (TestTurtleNegativeSyntax). -/
theorem t_turtle12_bad_7 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-bad-07.ttl")) turtle12_bad_7 = false := by decide +kernel

def turtle12_ann_2 : Text := cps! "PREFIX :       <http://example/>\nPREFIX xsd:     <http://www.w3.org/2001/XMLSchema#>\n\n:s :p :o {| :source [ :graph <http://host1/> ;\n                      :date \"2020-01-20\"^^xsd:date\n                    ] ;\n            :source [ :graph <http://host2/> ;\n                      :date \"2020-12-31\"^^xsd:date\n                    ]\n          |} .\n"

/-- `turtle12-ann-2` (TestTurtlePositiveSyntax). -/
theorem t_turtle12_ann_2 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-annotation-2.ttl")) turtle12_ann_2 = true := by decide +kernel

def turtle12_bad_ann_2 : Text := cps! "PREFIX : <http://example.com/ns#>\n\n:a :b :c {| :s :p :o |} .\n"

/-- `turtle12-bad-ann-2` (TestTurtleNegativeSyntax). -/
theorem t_turtle12_bad_ann_2 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-syntax-bad-ann-2.ttl")) turtle12_bad_ann_2 = false := by decide +kernel

def nt_ttl12_langdir_bad_1 : Text := cps! "<http://example/a> <http://example/b> \"Hello\"@en--unk .\n"

/-- `nt-ttl12-langdir-bad-1` (TestTurtleNegativeSyntax). -/
theorem t_nt_ttl12_langdir_bad_1 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/nt-ttl12-langdir-bad-1.ttl")) nt_ttl12_langdir_bad_1 = false := by decide +kernel

def turtle12_version_08 : Text := cps! "PREFIX : <http://example/>\n\nVERSION \"1.2\"\nversion \"1.2\"\n@version \"1.2\" .\n\n:s :p 1 .\n\nVERSION '1.2'\nversion '1.2'\n@version '1.2' .\n\n:s :p 2 .\n\nVERSION \"1.2-basic\"\nversion \"1.2-basic\"\n@version \"1.2-basic\" .\n\n:s :p 3 .\n"

/-- `turtle12-version-08` (TestTurtlePositiveSyntax). -/
theorem t_turtle12_version_08 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-version-08.ttl")) turtle12_version_08 = true := by decide +kernel

def turtle12_version_bad_01 : Text := cps! "VERSION 1.2\n"

/-- `turtle12-version-bad-01` (TestTurtleNegativeSyntax). -/
theorem t_turtle12_version_bad_01 : TurtleEval.conformsTurtle (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/syntax/turtle12-version-bad-01.ttl")) turtle12_version_bad_01 = false := by decide +kernel

/-! ### rdf-turtle/eval (12 of 32 cases) -/

def turtle12_rt_01 : Text := cps! "PREFIX : <http://example/>\n\n<<:s :p :o>> :q :z .\n"

def turtle12_rt_01_out : Text := cps! "_:anon <http://example/q> <http://example/z> .\n_:anon <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `turtle12-rt-01` (TestTurtleEval). -/
theorem t_turtle12_rt_01 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-rt-01.ttl") turtle12_rt_01 turtle12_rt_01_out = true := by decide +kernel

def turtle12_rt_02 : Text := cps! "PREFIX : <http://example/>\n\n:a :q <<:s :p :o>> .\n"

def turtle12_rt_02_out : Text := cps! "<http://example/a> <http://example/q> _:anon .\n_:anon <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `turtle12-rt-02` (TestTurtleEval). -/
theorem t_turtle12_rt_02 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-rt-02.ttl") turtle12_rt_02 turtle12_rt_02_out = true := by decide +kernel

def turtle12_rt_03 : Text := cps! "PREFIX : <http://example/>\n\n<< :s :p :o ~ :i >> :q :z .\n"

def turtle12_rt_03_out : Text := cps! "<http://example/i> <http://example/q> <http://example/z> .\n<http://example/i> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `turtle12-rt-03` (TestTurtleEval). -/
theorem t_turtle12_rt_03 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-rt-03.ttl") turtle12_rt_03 turtle12_rt_03_out = true := by decide +kernel

def turtle12_rt_04 : Text := cps! "PREFIX : <http://example/>\n\n:a :q << :s :p :o ~ :i >> .\n"

def turtle12_rt_04_out : Text := cps! "<http://example/a> <http://example/q> <http://example/i> .\n<http://example/i> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `turtle12-rt-04` (TestTurtleEval). -/
theorem t_turtle12_rt_04 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-rt-04.ttl") turtle12_rt_04 turtle12_rt_04_out = true := by decide +kernel

def turtle12_rt_05 : Text := cps! "PREFIX : <http://example/>\n\n<< :s :p :o ~ _:i >> :q :z .\n"

def turtle12_rt_05_out : Text := cps! "_:i <http://example/q> <http://example/z> .\n_:i <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `turtle12-rt-05` (TestTurtleEval). -/
theorem t_turtle12_rt_05 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-rt-05.ttl") turtle12_rt_05 turtle12_rt_05_out = true := by decide +kernel

def turtle12_rt_06 : Text := cps! "PREFIX : <http://example/>\n\n:a :q << :s :p :o ~ _:i >> .\n"

def turtle12_rt_06_out : Text := cps! "<http://example/a> <http://example/q> _:i .\n_:i <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `turtle12-rt-06` (TestTurtleEval). -/
theorem t_turtle12_rt_06 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-rt-06.ttl") turtle12_rt_06 turtle12_rt_06_out = true := by decide +kernel

def turtle12_rt_07 : Text := cps! "PREFIX : <http://example/>\n\n<< :s :p :o ~ >> :q :z .\n"

def turtle12_rt_07_out : Text := cps! "_:bn <http://example/q> <http://example/z> .\n_:bn <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `turtle12-rt-07` (TestTurtleEval). -/
theorem t_turtle12_rt_07 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-rt-07.ttl") turtle12_rt_07 turtle12_rt_07_out = true := by decide +kernel

def turtle12_rt_08 : Text := cps! "PREFIX : <http://example/>\n\n:a :q << :s :p :o ~ >> .\n"

def turtle12_rt_08_out : Text := cps! "<http://example/a> <http://example/q> _:bn .\n_:bn <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `turtle12-rt-08` (TestTurtleEval). -/
theorem t_turtle12_rt_08 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-rt-08.ttl") turtle12_rt_08 turtle12_rt_08_out = true := by decide +kernel

def turtle12_tt_03 : Text := cps! "BASE <http://example/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\n\n<s>rdf:reifies<<(<s2><q2><<(<s3><p3><o3>)>>)>>."

def turtle12_tt_03_out : Text := cps! "<http://example/s><http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies><<(<http://example/s2><http://example/q2><<(<http://example/s3><http://example/p3><http://example/o3>)>>)>>."

/-- `turtle12-tt-03` (TestTurtleEval). -/
theorem t_turtle12_tt_03 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-tt-03.ttl") turtle12_tt_03 turtle12_tt_03_out = true := by decide +kernel

def turtle12_annotation_03 : Text := cps! "PREFIX : <http://example/>\n\n:s :p :o {| :a :b |};\n    :p2 :o2 {| :a2 :b2 |},\n        :o3 {| :a3 :b3 |}.\n"

def turtle12_annotation_03_out : Text := cps! "<http://example/s> <http://example/p> <http://example/o> .\n<http://example/s> <http://example/p2> <http://example/o2> .\n<http://example/s> <http://example/p2> <http://example/o3> .\n_:a0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<(<http://example/s> <http://example/p> <http://example/o>)>> .\n_:a0 <http://example/a> <http://example/b> .\n_:a1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<(<http://example/s> <http://example/p2> <http://example/o2>)>> .\n_:a1 <http://example/a2> <http://example/b2> .\n_:a2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<(<http://example/s> <http://example/p2> <http://example/o3>)>> .\n_:a2 <http://example/a3> <http://example/b3> .\n"

/-- `turtle12-annotation-03` (TestTurtleEval). -/
theorem t_turtle12_annotation_03 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-annotation-03.ttl") turtle12_annotation_03 turtle12_annotation_03_out = true := by decide +kernel

def turtle12_annotation_07 : Text := cps! "PREFIX : <http://example/>\n\n:s :p :o {|:r :s |} .\n:s :p :o {|:t :u |} .\n"

def turtle12_annotation_07_out : Text := cps! "<http://example/s> <http://example/p> <http://example/o> .\n_:anno1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<(<http://example/s> <http://example/p> <http://example/o>)>> .\n_:anno1 <http://example/r> <http://example/s> .\n_:anno2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<(<http://example/s> <http://example/p> <http://example/o>)>> .\n_:anno2 <http://example/t> <http://example/u> .\n"

/-- `turtle12-annotation-07` (TestTurtleEval). -/
theorem t_turtle12_annotation_07 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-annotation-07.ttl") turtle12_annotation_07 turtle12_annotation_07_out = true := by decide +kernel

def turtle12_reified_triples_annotation_01 : Text := cps! "PREFIX : <http://example/>\n\n:s :p :o {| :r <<:s1 :p1 :o1>> |} .\n"

def turtle12_reified_triples_annotation_01_out : Text := cps! "<http://example/s> <http://example/p> <http://example/o> .\n_:a0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<(<http://example/s> <http://example/p> <http://example/o>)>> .\n_:a0 <http://example/r> _:a1 .\n_:a1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<(<http://example/s1> <http://example/p1> <http://example/o1>)>> .\n"

/-- `turtle12-reified-triples-annotation-01` (TestTurtleEval). -/
theorem t_turtle12_reified_triples_annotation_01 : evalT (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-turtle/eval/turtle12-eval-reified-triples-annotation-01.ttl") turtle12_reified_triples_annotation_01 turtle12_reified_triples_annotation_01_out = true := by decide +kernel

/-! ### rdf-trig/syntax (4 of 38 cases) -/

def trig12_1 : Text := cps! "PREFIX : <http://example/>\n\n:G {\n  :s :p :o .\n  <<:s :p :o>> :q 123 .\n}\n"

/-- `trig12-1` (TestTrigPositiveSyntax). -/
theorem t_trig12_1 : TurtleEval.conformsTrig (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-trig/syntax/trig12-syntax-basic-01.trig")) trig12_1 = true := by decide +kernel

def trig12_2 : Text := cps! "PREFIX : <http://example/>\n\n:G {\n  :s :p :o .\n  :x :p <<:s :p :o>> .\n}\n"

/-- `trig12-2` (TestTrigPositiveSyntax). -/
theorem t_trig12_2 : TurtleEval.conformsTrig (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-trig/syntax/trig12-syntax-basic-02.trig")) trig12_2 = true := by decide +kernel

def trig12_bad_1 : Text := cps! "PREFIX : <http://example/>\n\n:G {\n  :s :p :o .\n  :x <<:s :p :o>> 123 .\n}\n"

/-- `trig12-bad-1` (TestTrigNegativeSyntax). -/
theorem t_trig12_bad_1 : TurtleEval.conformsTrig (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-trig/syntax/trig12-syntax-bad-01.trig")) trig12_bad_1 = false := by decide +kernel

def trig12_bad_2 : Text := cps! "PREFIX : <http://example/>\n\n:G {\n  :s :p :o .\n  <<3 :p :o >> :q :z .\n}\n"

/-- `trig12-bad-2` (TestTrigNegativeSyntax). -/
theorem t_trig12_bad_2 : TurtleEval.conformsTrig (testParamsBase (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-trig/syntax/trig12-syntax-bad-02.trig")) trig12_bad_2 = false := by decide +kernel

/-! ### rdf-trig/eval (4 of 26 cases) -/

def trig12_rt_01 : Text := cps! "PREFIX : <http://example/>\n\n:G {<<:s :p :o>> :q :z .}\n"

def trig12_rt_01_out : Text := cps! "_:anon <http://example/q> <http://example/z> <http://example/G> .\n_:anon <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> <http://example/G> .\n"

/-- `trig12-rt-01` (TestTrigEval). -/
theorem t_trig12_rt_01 : evalQ (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-trig/eval/trig12-eval-rt-01.trig") trig12_rt_01 trig12_rt_01_out = true := by decide +kernel

def trig12_rt_02 : Text := cps! "PREFIX : <http://example/>\n\n:G {:a :q <<:s :p :o>> .}\n"

def trig12_rt_02_out : Text := cps! "<http://example/a> <http://example/q> _:anon <http://example/G> .\n_:anon <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> <http://example/G> .\n"

/-- `trig12-rt-02` (TestTrigEval). -/
theorem t_trig12_rt_02 : evalQ (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-trig/eval/trig12-eval-rt-02.trig") trig12_rt_02 trig12_rt_02_out = true := by decide +kernel

def trig12_rt_03 : Text := cps! "PREFIX : <http://example/>\n\n:G {<< :s :p :o ~ :i >> :q :z .}\n"

def trig12_rt_03_out : Text := cps! "<http://example/i> <http://example/q> <http://example/z> <http://example/G> .\n<http://example/i> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> <http://example/G> .\n"

/-- `trig12-rt-03` (TestTrigEval). -/
theorem t_trig12_rt_03 : evalQ (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-trig/eval/trig12-eval-rt-03.trig") trig12_rt_03 trig12_rt_03_out = true := by decide +kernel

def trig12_rt_04 : Text := cps! "PREFIX : <http://example/>\n\n:a :q << :s :p :o ~ :i >> .\n"

def trig12_rt_04_out : Text := cps! "<http://example/a> <http://example/q> <http://example/i> .\n<http://example/i> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example/s> <http://example/p> <http://example/o> )>> .\n"

/-- `trig12-rt-04` (TestTrigEval). -/
theorem t_trig12_rt_04 : evalQ (cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-trig/eval/trig12-eval-rt-04.trig") trig12_rt_04 trig12_rt_04_out = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdf12Syntax.SuiteTurtle
