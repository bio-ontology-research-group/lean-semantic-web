import LeanSemanticWeb.Specs.WebAnnotation.Base
import LeanSemanticWeb.Specs.WebAnnotation.Context
import LeanSemanticWeb.Specs.WebAnnotation.Graph
import LeanSemanticWeb.Specs.WebAnnotation.Check1
import LeanSemanticWeb.Specs.WebAnnotation.Check2
import LeanSemanticWeb.Specs.WebAnnotation.Check3
import LeanSemanticWeb.Specs.WebAnnotation.Ontology
import LeanSemanticWeb.Specs.WebAnnotation.Compare
import LeanSemanticWeb.Specs.WebAnnotation.Vocab
import LeanSemanticWeb.Specs.WebAnnotation.Tables
import LeanSemanticWeb.Specs.WebAnnotation.ExampleData
import LeanSemanticWeb.Specs.WebAnnotation.ExamplesCheck1
import LeanSemanticWeb.Specs.WebAnnotation.ExamplesCheck2
import LeanSemanticWeb.Specs.WebAnnotation.ExamplesCheck3
import LeanSemanticWeb.Specs.WebAnnotation.ExamplesCheck4
import LeanSemanticWeb.Specs.WebAnnotation.ExamplesShould
import LeanSemanticWeb.Specs.WebAnnotation.VocabExamples
import LeanSemanticWeb.Specs.WebAnnotation.Tests
import LeanSemanticWeb.Specs.WebAnnotation.VocabExamples2
import LeanSemanticWeb.Specs.WebAnnotation.OntologyComments
import LeanSemanticWeb.Specs.WebAnnotation.Completion
import LeanSemanticWeb.Specs.WebAnnotation.Gaps

/-!
# Web Annotation Data Model and Web Annotation Vocabulary: complete Lean translation

Namespace `LeanSemanticWeb.Specs.WebAnnotation`. Sources: W3C Recommendations of 23 February 2017,
https://www.w3.org/TR/annotation-model/ and https://www.w3.org/TR/annotation-vocab/, the JSON-LD
context https://www.w3.org/ns/anno.jsonld and the ontology http://www.w3.org/ns/oa# (Turtle).

Parts, in order:
* `Base`: JSON values, issues and severities, parameters (IRI syntax, media types, BCP 47, SVG),
  lexical checks (UTC `xsd:dateTime`, `xsd:nonNegativeInteger`).
* `Context`: the context `anno.jsonld`, term by term, and its comparison with the key index of the model.
* `Graph`: RDF terms and graphs, the mapping from the JSON shape to RDF (`toGraph`).
* `Check1`, `Check2`, `Check3`: every cardinality and typing clause of the model as data (`rows`, ...),
  the interpreter `walk` over a view of a resource, and the two validity checks `checkJson` (abstract
  annotation) and `checkGraph` (RDF graph).
* `Ontology`, `Compare`: the published ontology and the vocabulary document, transcribed and compared.
* `Vocab`: the vocabulary's required/recommended predicates, ranges and RDFS entailments as checks.
* `Tables`: Appendix A, the small algorithms and relations of the model.
* `ExampleData`, `ExamplesCheck1` to `ExamplesCheck4`: the 44 numbered examples of the model and their checks.  `VocabExamples`: examples of the vocabulary.
* `Tests`: one violating document per clause; algorithms on the examples of the text.
* Completion pass (December 2026): `VocabExamples2` (remaining class examples of the vocabulary),
  `OntologyComments` (comments and header of the ontology, motivation descriptions of the model),
  `Completion` (rooted graphs, body-target pairs, text selection with refinement, recommendations of
  Sections 4 and 4.2, the traversal theorem, `Prefer` headers, extensions).

Nothing here imports another module of `LeanSemanticWeb.Logic`.
-/
