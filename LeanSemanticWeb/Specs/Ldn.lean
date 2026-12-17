import LeanSemanticWeb.Specs.Ldn.Http
import LeanSemanticWeb.Specs.Ldn.Discovery
import LeanSemanticWeb.Specs.Ldn.Protocol
import LeanSemanticWeb.Specs.Ldn.Receiver
import LeanSemanticWeb.Specs.Ldn.Witness
import LeanSemanticWeb.Specs.Ldn.Examples
import LeanSemanticWeb.Specs.Ldn.WebSubCore
import LeanSemanticWeb.Specs.Ldn.WebSubHub
import LeanSemanticWeb.Specs.Ldn.WebSubExamples
import LeanSemanticWeb.Specs.Ldn.WebSubRun
/-!
  LeanSemanticWeb.Specs.Ldn

  Linked Data Notifications (W3C Recommendation, 2 May 2017), translated in full, with HTTP as
  an explicit parameter model, and WebSub (W3C Recommendation, edition of 2 June 2026) as a
  secondary document:

  * `Ldn.Http` — local RDF model; HTTP requests and responses with headers as data; the
    delegated grammars and algorithms (media types, `Link`, URI resolution, RDF parsing and
    serialisation, content negotiation, host tests) as fields of `Env`, with `Env.WF`.
  * `Ldn.Discovery` — 3.1: the two discovery mechanisms, the order and fragment rules, "only one
    Inbox", an executable discovery procedure proved to satisfy them.
  * `Ldn.Protocol` — 2.1, 3.2, 3.3, 3.4, 4, 5: one `Prop` per MUST / checkable SHOULD clause for
    senders, receivers (over any receiver state machine) and consumers.
  * `Ldn.Receiver` — an executable receiver; `ref_conforms` and `ref_should`: it satisfies every
    receiver clause.  `Ldn.Witness` shows the hypotheses of those theorems can be met.
  * `Ldn.Examples` — the document's discovery, sending, receiver and consumer examples.
  * `Ldn.WebSubCore`, `Ldn.WebSubHub`, `Ldn.WebSubExamples`, `Ldn.WebSubRun` — WebSub: definitions, discovery,
    subscription parameters, validation and verification of intent, leases, content
    distribution and signatures; a reference hub and subscriber with proofs; Examples 1 to 4
    and a complete subscription run.

  Coverage, limits and observations: coverage/ldn.md.
-/

namespace LeanSemanticWeb.Specs.Ldn
end LeanSemanticWeb.Specs.Ldn
