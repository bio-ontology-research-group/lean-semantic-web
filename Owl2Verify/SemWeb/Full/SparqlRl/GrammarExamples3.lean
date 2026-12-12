import Owl2Verify.SemWeb.Full.SparqlRl.Grammar
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.GrammarExamples3

  The grammar of SPARQL 1.2 RL 7.6 run on the document's example texts (part 3 of 3; split
  because the kernel checks of many texts in one file run out of memory).
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.GrammarExamples3
open Owl2Verify.SemWeb.Full.SparqlRl.Ebnf Owl2Verify.SemWeb.Full.SparqlRl.Grammar

def rec (s : String) : Bool := recognize grammar 100 s

/-- Example 10 (NOT GROUND, SET, a cast). -/
theorem grammar_example10 :
    rec "RULE  { ?x :distanceKilometers ?kilometers }\nWHERE {\n    ?x :distanceMiles ?miles .\n    NOT GROUND { ?x :distanceKilometers ?km }\n    SET ( ?kilometers := xsd:integer(?miles * 1.60934))\n}" = true := by
  decide +kernel

/-- Example 11 (WHERE GROUND). -/
theorem grammar_example11 :
    rec "RULE  { ?x :distanceKilometers ?kilometers }\nWHERE GROUND {\n    ?x :distanceMiles ?miles .\n    NOT { ?x :distanceKilometers ?km }\n    SET ( ?kilometers := xsd:integer(?miles * 1.60934))\n}" = true := by
  decide +kernel

/-- [5]: prologue items may come between rules; [10] IMPORTS; [8] VERSION. -/
theorem grammar_prologue :
    rec "VERSION \"1.2\"\nIMPORTS <http://example/lib>\nRULE {} WHERE {}\nBASE <http://example/>\nDATA { <a> <b> <c> }" = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlRl.GrammarExamples3
