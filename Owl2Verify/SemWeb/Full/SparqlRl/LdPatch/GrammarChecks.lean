import Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Grammar
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.GrammarChecks

  The LD Patch grammar (Section 6) run on the document's example patches and on
  non-sentences.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.GrammarChecks
open Owl2Verify.SemWeb.Full.SparqlRl.Ebnf Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Grammar

def rec (s : String) : Bool := recognize grammar 100 s

/-! Example 2 is checked statement by statement (the kernel check of the whole text runs out
    of memory); `ldpatch ::= prologue statement*`, so a sequence of statements each of which is
    a document is a document. -/

theorem example2_prologue :
    rec "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n@prefix profile: <http://ogp.me/ns/profile#> ." = true := by
  decide +kernel

theorem example2_delete : rec "Delete { <#> profile:first_name \"Tim\" } ." = true := by decide +kernel

theorem example2_add :
    rec "Add {\n  <#> profile:first_name \"Timothy\" ;\n    profile:image <https://example.org/timbl.jpg> .\n} ." = true := by
  decide +kernel

theorem example2_bind_cut :
    rec "Bind ?workLocation <#> / schema:workLocation .\nCut ?workLocation ." = true := by decide +kernel

theorem example2_updateList : rec "UpdateList <#> ex:preferredLanguages 1..2 ( \"fr-CH\" ) ." = true := by
  decide +kernel

/-- Example 2 and Example 20: Bind with a filter. -/
theorem example2_bind_filter :
    rec "Bind ?event <#> / schema:performerIn [ / schema:url = <https://www.w3.org/2012/ldp/wiki/F2F5> ]  ." = true := by
  decide +kernel

theorem example2_add_var : rec "Add { ?event rdf:type schema:Event } ." = true := by decide +kernel

theorem example2_bind_unicity :
    rec "Bind ?ted <http://conferences.ted.com/TED2009/> / ^schema:url ! ." = true := by decide +kernel

theorem example2_delete_var : rec "Delete { ?ted schema:startDate \"2009-02-04\" } ." = true := by
  decide +kernel

theorem example2_add_nested :
    rec "Add { ?ted schema:location [ schema:name \"LB\" ; schema:geo [ schema:latitude \"33.7817\" ] ] } ." = true := by
  decide +kernel

/-- Examples 5, 7, 9, 11, 13, 15, 17 (slices). -/
theorem list_examples :
    rec "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..2 ( \"fr\" ) ." = true ∧
    rec "UpdateList <#> <http://example.org/vocab#preferredLanguages> 2..2 ( \"en\" \"fr\" ) ." = true ∧
    rec "UpdateList <#> <http://example.org/vocab#preferredLanguages> .. ( \"en\" \"fr\" ) ." = true ∧
    rec "UpdateList <#> <http://example.org/vocab#preferredLanguages> 2.. ( \"en\" \"fr\" ) ." = true ∧
    rec "UpdateList <#> <http://example.org/vocab#preferredLanguages> -3.. ( \"en\" \"fr\" ) ." = true ∧
    rec "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..3 ( ) ." = true ∧
    rec "UpdateList <#> <http://example.org/vocab#preferredLanguages> 0.. ( ) ." = true := by
  decide +kernel

/-- Short keywords, AddNew / DeleteExisting, StepAt. -/
theorem short_forms :
    rec "B ?x <#> / <p> / 2 / -1 ! .\nAN { ?x <p> 1 } .\nDE { ?x <p> 1 } .\nC ?x .\nUL ?x <p> .. ( ) ." = true := by
  decide +kernel

/-- Non-sentences: an empty argument graph, an UpdateList without collection, `@PREFIX`, a
    `$` variable (LD Patch allows only VAR1), a Cut on an IRI. -/
theorem non_sentences :
    rec "Add { } ." = false ∧
    rec "UpdateList <#> <p> 2..4 ." = false ∧
    rec "@PREFIX ex: <http://example.org/> ." = false ∧
    rec "Cut $x ." = false ∧
    rec "Cut <#> ." = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.GrammarChecks
