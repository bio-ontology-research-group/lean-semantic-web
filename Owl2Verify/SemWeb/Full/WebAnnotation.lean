import Owl2Verify.SemWeb.Full.WebAnnotation.Base
import Owl2Verify.SemWeb.Full.WebAnnotation.Context
import Owl2Verify.SemWeb.Full.WebAnnotation.Graph
import Owl2Verify.SemWeb.Full.WebAnnotation.Check1
import Owl2Verify.SemWeb.Full.WebAnnotation.Check2
import Owl2Verify.SemWeb.Full.WebAnnotation.Check3
import Owl2Verify.SemWeb.Full.WebAnnotation.Ontology
import Owl2Verify.SemWeb.Full.WebAnnotation.Compare
import Owl2Verify.SemWeb.Full.WebAnnotation.Vocab
import Owl2Verify.SemWeb.Full.WebAnnotation.Tables
import Owl2Verify.SemWeb.Full.WebAnnotation.ExampleData
import Owl2Verify.SemWeb.Full.WebAnnotation.ExamplesCheck1
import Owl2Verify.SemWeb.Full.WebAnnotation.ExamplesCheck2
import Owl2Verify.SemWeb.Full.WebAnnotation.ExamplesCheck3
import Owl2Verify.SemWeb.Full.WebAnnotation.ExamplesCheck4
import Owl2Verify.SemWeb.Full.WebAnnotation.ExamplesShould
import Owl2Verify.SemWeb.Full.WebAnnotation.VocabExamples
import Owl2Verify.SemWeb.Full.WebAnnotation.Tests
import Owl2Verify.SemWeb.Full.WebAnnotation.VocabExamples2
import Owl2Verify.SemWeb.Full.WebAnnotation.OntologyComments
import Owl2Verify.SemWeb.Full.WebAnnotation.Completion
import Owl2Verify.SemWeb.Full.WebAnnotation.Gaps

/-!
# Web Annotation Data Model and Web Annotation Vocabulary: complete Lean translation

Namespace `Owl2Verify.SemWeb.Full.WebAnnotation`. Sources: W3C Recommendations of 23 February 2017,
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

Nothing here imports another module of `Owl2Verify.SemWeb`.
-/
