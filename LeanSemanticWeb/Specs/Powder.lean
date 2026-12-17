import LeanSemanticWeb.Specs.Powder.Regex
import LeanSemanticWeb.Specs.Powder.Grouping
import LeanSemanticWeb.Specs.Powder.Document
import LeanSemanticWeb.Specs.Powder.Base
import LeanSemanticWeb.Specs.Powder.PowderS
import LeanSemanticWeb.Specs.Powder.Processor
import LeanSemanticWeb.Specs.Powder.Linking
import LeanSemanticWeb.Specs.Powder.Theorems
import LeanSemanticWeb.Specs.Powder.ExamplesFormal
import LeanSemanticWeb.Specs.Powder.ExamplesGrouping
import LeanSemanticWeb.Specs.Powder.ExamplesDR

/-!
# POWDER (Protocol for Web Description Resources), W3C Recommendations of 1 September 2009

Lean translation of
* POWDER: Formal Semantics <https://www.w3.org/TR/powder-formal/> (main document),
* POWDER: Grouping of Resources <https://www.w3.org/TR/powder-grouping/>,
* POWDER: Description Resources <https://www.w3.org/TR/powder-dr/>,
with the errata page <https://www.w3.org/2007/powder/powder-errata>.

Parts (namespace `LeanSemanticWeb.Specs.Powder`):
* `Powder.Regex`: the regular-expression parameter `RegexEngine` and a reference instance of
  the XSD/XQuery fragment POWDER uses (strict and lenient escape modes).
* `Powder.Grouping`: white-space lists, IRI components, canonicalisation, IRI constraints and
  their operational meaning, conformance of IRI set definitions.
* `Powder.Document`: POWDER / POWDER-BASE documents, document conformance, the POWDER-S
  vocabulary, media types, temporal validity, error codes, processor clauses.
* `Powder.Base`: the POWDER → POWDER-BASE transformation (FORMAL 4.1, 4.2, 4.5).
* `Powder.PowderS`: POWDER-S abstract syntax, the POWDER-BASE → POWDER-S transformation,
  interpretations, the semantic extension (FORMAL 4.3) and its OWL 2 variant (FORMAL 4.6).
* `Powder.Processor`: `describe(u)` (DR 3) and the SPARQL characterisation (FORMAL 5).
* `Powder.Theorems`: what the semantic extension delivers and where it stops.
* `Powder.ExamplesFormal`, `Powder.ExamplesGrouping`, `Powder.ExamplesDR`: the documents'
  examples and tables as checks.
-/
