import LeanSemanticWeb.Specs.LdPatch

/-!
  Defect statements for the LD Patch module (batch d14).
-/

namespace LeanSemanticWeb.Specs.LdPatch.DefectProofs
open LeanSemanticWeb.Specs.LdPatch LeanSemanticWeb.Specs.LdPatch.TestSuite

/-- LD-PATCH-O13, 6 [18] / 4.3.8: the IRI reference `<…/\u0020>` matches the grammar of
    `IRIREF` (the escape is a `UCHAR`) and decodes to a space, a character the production
    excludes when written literally (`<a b>` is rejected, existing `Examples3`); the same holds
    for `\u003C` (`<`). -/
theorem ld_patch_o13_iriref_escape_decodes_to_excluded :
    lexIRIREF (cps! "<http://a/\\u0020>") = some (cps! "http://a/ ", []) ∧
    lexIRIREF (cps! "<http://a/\\u003C>") = some (cps! "http://a/<", []) ∧
    lexIRIREF (cps! "<http://a/ >") = none ∧
    lexIRIREF (cps! "<http://a/<>") = none := by
  decide +kernel

/-- LD-PATCH-O13, 4.3.8 and the test suite: the test `turtle-eval-bad-01` (an `Add` of a triple
    whose subject IRI is `<http://www.w3.org/2013/TurtleTests/\u0020>`) expects status 422 and
    the graph unchanged; the transcribed specification answers 200 instead (the empty data graph
    stands for the test's data), so the test's negative-evaluation expectation fails. -/
theorem ld_patch_o13_turtle_eval_bad_01 :
    negEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl") (cps! "")
      (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/\\u0020> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n") 422 = false ∧
    (match parseData sampleEnv (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl") (cps! "") with
     | .ok G => (serve sampleEnv (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl") G
          (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/\\u0020> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n")).code
     | .error _ => 0) = 200 := by
  decide +kernel

/-- Production labels of Section 6 that occur twice, transcribed as (label, left-hand side)
    from the text: `[17]` INDEX and String, `[18]` graph and IRIREF, `[166s]` VARNAME and
    PN_CHARS. -/
def printedLabels : List (String × String) :=
  [("[17]", "INDEX"), ("[17]", "String"), ("[18]", "graph"), ("[18]", "IRIREF"),
   ("[166s]", "VARNAME"), ("[166s]", "PN_CHARS")]

/-- LD-PATCH-O15, 6: the labels do not identify the productions: a label maps to two
    different left-hand sides (and so "production [17]" is ambiguous). -/
theorem ld_patch_o15_labels_not_unique :
    printedLabels.all (fun (l, a) => (printedLabels.filter (fun (l', _) => l' == l)).any
      (fun (_, b) => b != a)) = true := by
  decide +kernel

/-- LD-PATCH-O15, 6 [4] and [13]: `[13] path` is a `*`-repetition and so already derives the
    empty path, which makes `path?` in `[4]` redundant; the transcribed parser accepts a Bind
    with no path at all (the path is empty), as the starred `[13]` alone would allow. -/
theorem ld_patch_o15_bind_without_path_parses :
    posSyntax (cps! "http://example.org/") (cps! "Bind ?x <#> .") = true := by
  decide +kernel

end LeanSemanticWeb.Specs.LdPatch.DefectProofs
