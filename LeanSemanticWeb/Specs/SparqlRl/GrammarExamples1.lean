import LeanSemanticWeb.Specs.SparqlRl.Grammar
/-!
  LeanSemanticWeb.Specs.SparqlRl.GrammarExamples1

  The grammar of SPARQL 1.2 RL 7.6 run on the document's example texts (part 1 of 3; split
  because the kernel checks of many texts in one file run out of memory).
-/

namespace LeanSemanticWeb.Specs.SparqlRl.GrammarExamples1
open LeanSemanticWeb.Specs.SparqlRl.Ebnf LeanSemanticWeb.Specs.SparqlRl.Grammar

def rec (s : String) : Bool := recognize grammar 100 s

/-- Example 1 (rules), with the prefix declaration of 1.2. -/
theorem grammar_example1 :
    rec "PREFIX : <http://example/>\nRULE { ?x :dependsOn ?y } WHERE { ?x :callsService ?y }\nRULE { ?x :dependsOn ?y } WHERE { ?x :queriesDatabase ?y }" = true := by
  decide +kernel

/-- Example 4 (FILTER with a decimal). -/
theorem grammar_example4 :
    rec "RULE { ?x :status :criticallyExposed }\nWHERE {\n    ?x :exposedTo ?v .\n    ?v :severity ?s .\n    FILTER(?s >= 9.0)\n}" = true := by
  decide +kernel

/-- Example 5 (NOT). -/
theorem grammar_example5 :
    rec "RULE { ?x :status :safeToDeploy }\nWHERE {\n    ?x rdf:type :Component .\n    NOT { ?x :status :criticallyExposed }\n}" = true := by
  decide +kernel

end LeanSemanticWeb.Specs.SparqlRl.GrammarExamples1
