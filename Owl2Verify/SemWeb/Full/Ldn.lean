import Owl2Verify.SemWeb.Full.Ldn.Http
import Owl2Verify.SemWeb.Full.Ldn.Discovery
import Owl2Verify.SemWeb.Full.Ldn.Protocol
import Owl2Verify.SemWeb.Full.Ldn.Receiver
import Owl2Verify.SemWeb.Full.Ldn.Witness
import Owl2Verify.SemWeb.Full.Ldn.Examples
import Owl2Verify.SemWeb.Full.Ldn.WebSubCore
import Owl2Verify.SemWeb.Full.Ldn.WebSubHub
import Owl2Verify.SemWeb.Full.Ldn.WebSubExamples
import Owl2Verify.SemWeb.Full.Ldn.WebSubRun
/-!
  Owl2Verify.SemWeb.Full.Ldn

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

  Coverage, limits and observations: audit/semweb/coverage/ldn.md.
-/

namespace Owl2Verify.SemWeb.Full.Ldn
end Owl2Verify.SemWeb.Full.Ldn
