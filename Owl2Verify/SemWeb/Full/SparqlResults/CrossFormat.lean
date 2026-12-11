import Owl2Verify.SemWeb.Full.SparqlResults.XmlExamples
import Owl2Verify.SemWeb.Full.SparqlResults.JsonExamples
import Owl2Verify.SemWeb.Full.SparqlResults.CsvExamples
import Owl2Verify.SemWeb.Full.SparqlResults.TsvExamples

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.CrossFormat

  Comparisons between the formats' own examples.
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

/-- JSON section 5 says its example "is a serialization of the XML document output.srx".  The
two documents have the same header variables and the same first solution (as partial
functions, on every header variable). -/
theorem json5_xml_same_header_vars : ex5Doc.head.vars = outputDoc.head.vars := rfl

theorem json5_xml_first_solution_agree :
    (match ex5Doc.body, outputDoc.body with
     | .bindings (a :: _), .bindings (b :: _) =>
         ex5Doc.head.vars.all (fun v => a.get v == b.get v)
     | _, _ => false) = true := by decide

/-- ... but the second solution differs: output.srx binds `age` to 30 for Bob, the JSON example
omits it.  So the two documents are not the same results. -/
theorem json5_xml_second_solution_differs :
    (match ex5Doc.body, outputDoc.body with
     | .bindings (_ :: a :: _), .bindings (_ :: b :: _) =>
         ex5Doc.head.vars.all (fun v => a.get v == b.get v)
     | _, _ => true) = false := by decide

theorem json5_ne_output_srx : ex5Doc ≠ outputDoc := by decide

/-- The links differ too: the XML example links "example.rq", the JSON one the absolute URL
of the same file. -/
theorem json5_xml_links_differ : ex5Doc.head.links ≠ outputDoc.head.links := by decide

end Owl2Verify.SemWeb.Full.SparqlResults
