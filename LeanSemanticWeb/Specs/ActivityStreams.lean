import LeanSemanticWeb.Specs.ActivityStreams.Base
import LeanSemanticWeb.Specs.ActivityStreams.Grammar
import LeanSemanticWeb.Specs.ActivityStreams.Vocab
import LeanSemanticWeb.Specs.ActivityStreams.VocabChecks
import LeanSemanticWeb.Specs.ActivityStreams.Context
import LeanSemanticWeb.Specs.ActivityStreams.ContextChecks
import LeanSemanticWeb.Specs.ActivityStreams.Ontology
import LeanSemanticWeb.Specs.ActivityStreams.Model
import LeanSemanticWeb.Specs.ActivityStreams.Processing
import LeanSemanticWeb.Specs.ActivityStreams.ExData1
import LeanSemanticWeb.Specs.ActivityStreams.ExData2
import LeanSemanticWeb.Specs.ActivityStreams.ExData3
import LeanSemanticWeb.Specs.ActivityStreams.ExData4
import LeanSemanticWeb.Specs.ActivityStreams.ExCheck1
import LeanSemanticWeb.Specs.ActivityStreams.ExCheck2
import LeanSemanticWeb.Specs.ActivityStreams.ExCheck3
import LeanSemanticWeb.Specs.ActivityStreams.ExCheck4
import LeanSemanticWeb.Specs.ActivityStreams.TestData
import LeanSemanticWeb.Specs.ActivityStreams.TestSuite
import LeanSemanticWeb.Specs.ActivityStreams.Implementations

/-!
# Activity Streams 2.0 and Activity Vocabulary: complete Lean translation

Namespace `LeanSemanticWeb.Specs.ActivityStreams`. Sources: W3C Recommendations of 23 May 2017,
https://www.w3.org/TR/activitystreams-core/ (Core) and
https://www.w3.org/TR/activitystreams-vocabulary/ (Vocab), the errata at
https://github.com/w3c/activitystreams/blob/master/ERRATA.md, the JSON-LD context
https://www.w3.org/ns/activitystreams (served as `application/ld+json`), the non-normative
ontology https://www.w3.org/ns/activitystreams-owl, and the test suite
https://github.com/w3c/activitystreams/tree/master/test.

Parts, in order:
* `Base`: JSON values, decimals, character helpers, UTF-8 (Core 2), IRI scheme test and the
  RFC 3987 IRI-to-URI mapping (Core 2.2).
* `Grammar`: `as2-date-time` (Core 2.3, published and errata forms), `xsd:duration`, BCP 47 tags,
  link relations, MIME types, the `profile` media type parameter and media type rules (Core 8.1,
  Appendix B).
* `Vocab`, `VocabChecks`: every type and property row of the Vocabulary as data, the derived
  relations (super-types, inherited properties, domains, disjointness, sub-properties), and
  comparisons with the Core lists and the errata.
* `Context`, `ContextChecks`: the normative context, context processing and IRI expansion (Core
  2.1, 5.1), and their comparison with the vocabulary.
* `Ontology`: the published ontology and its differences from the normative tables.
* `Model`: every document-level clause as data (`Code`) and the conformance check `checkDoc`.
* `Processing`: consumers and intermediaries (extensions, natural language values, text
  representation, bidirectional text, paging, audience and `bto`/`bcc` removal, re-serialization,
  Activity Streams 1.0 conversion).
* `ExData1` to `ExData4`, `ExCheck1` to `ExCheck4`: the 32 Core examples, the 159 Vocabulary
  examples and the 12 errata versions, with their checks.
* `TestData`, `TestSuite`: 45 documents of the official test suite and the agreement with it.

Nothing here imports another module of `LeanSemanticWeb.Logic`.
-/
