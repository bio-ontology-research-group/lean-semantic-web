import Owl2Verify.SemWeb.Full.SparqlRl.Grammar
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.GrammarExamples2

  The grammar of SPARQL 1.2 RL 7.6 run on the document's example texts (part 2 of 3; split
  because the kernel checks of many texts in one file run out of memory).
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.GrammarExamples2
open Owl2Verify.SemWeb.Full.SparqlRl.Ebnf Owl2Verify.SemWeb.Full.SparqlRl.Grammar

def rec (s : String) : Bool := recognize grammar 100 s

/-- Example 7 (blank node property list in the head). -/
theorem grammar_example7 :
    rec "RULE { [] rdf:type :Notification ; :concerns ?x }\nWHERE { ?x :status :criticallyExposed }" = true := by
  decide +kernel

/-- Example 8 (GROUP BY with COUNT). -/
theorem grammar_example8 :
    rec "RULE { ?x :vulnerabilityCount ?n }\nWHERE {\n    ?x rdf:type :Component .\n    GROUP BY ?x { ?x :exposedTo ?v } [ ?n := COUNT(*) ]\n}" = true := by
  decide +kernel

/-- Example 9 (DATA block with comments). -/
theorem grammar_example9 :
    rec "DATA {\n    # Versions 2.0.0 and earlier suffer a known vulnerability\n    :appV2 rdf:type :Component ;\n           :version \"2.0.0\" ;\n           :status :criticallyExposed .\n}" = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlRl.GrammarExamples2
