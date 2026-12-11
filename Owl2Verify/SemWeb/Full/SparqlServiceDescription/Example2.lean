import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example1

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000
/-- The example satisfies every usage condition of Section 3, whether the vocabulary is read
from the document (`docTriples`) or from the published file (`fileTriples`). -/
theorem example_usage_ok_doc : usageOK docTriples exampleTurtle = true := by decide +kernel
theorem example_usage_ok_file : usageOK fileTriples exampleTurtle = true := by decide +kernel


end Owl2Verify.SemWeb.Full.SparqlServiceDescription
