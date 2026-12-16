import Owl2Verify.SemWeb.Full.ActivityPub.Base
import Owl2Verify.SemWeb.Full.ActivityPub.State
import Owl2Verify.SemWeb.Full.ActivityPub.Handlers
import Owl2Verify.SemWeb.Full.ActivityPub.Clauses
import Owl2Verify.SemWeb.Full.ActivityPub.Lemmas
import Owl2Verify.SemWeb.Full.ActivityPub.ProofsOut
import Owl2Verify.SemWeb.Full.ActivityPub.ProofsIn
import Owl2Verify.SemWeb.Full.ActivityPub.Witness
import Owl2Verify.SemWeb.Full.ActivityPub.Examples
import Owl2Verify.SemWeb.Full.ActivityPub.Network
import Owl2Verify.SemWeb.Full.ActivityPub.Misc
import Owl2Verify.SemWeb.Full.ActivityPub.Gaps
import Owl2Verify.SemWeb.Full.ActivityPub.Delivery
/-!
  Owl2Verify.SemWeb.Full.ActivityPub

  ActivityPub (W3C Recommendation, 23 January 2018), translated as a state machine over a
  server-state datatype, with HTTP requests and responses as data and everything the document
  delegates as parameters.  The errata page (W3C wiki, last edited 16 February 2026) is
  translated where it changes formal content.

  * `Base` — JSON; the part of the Activity Streams 2.0 data model ActivityPub needs (defined
    here, the ActivityStreams module is not imported); the Public collection; media types;
    HTTP requests and responses.
  * `State` — parameters (`Env`, `Env.WF`), implementation choices (`Config`), the server state
    (`Server`, `Coll`), edits as data (`Edit`, `Server.apply`); identifiers (3.1), `source`
    (3.3), ID normalisation (4), actors and endpoints (4.1), visibility (3.2, 5), partial update
    (6.3.1) and tombstones (6.4); delivery targeting (7.1, 7.1.3) and the forwarding conditions
    (7.1.2).
  * `Handlers` — the reference server: outbox POST (6, 6.1-6.11), inbox POST (5.2, 7, 7.2-7.12),
    GET (3.2, 5); `handle`, `step`, `run`.
  * `Clauses` — every requirement with formal content as a `Prop` over any handler on the state
    datatype, over client requests, or over the targeting algorithm; errata variants; the three
    conformance classes of 2.1.
  * `Lemmas`, `ProofsOut`, `ProofsIn` — the reference server satisfies the clauses:
    `ref_serverConforms`, `ref_serverShould`, `ref_federatedConforms`; `Witness` instantiates
    them with a concrete well-formed environment.
  * `Examples`, `Network` — Examples 1-17 and multi-server runs (Alyssa and Ben, Follow /
    Accept / Reject, forwarding, Block, Undo, sharedInbox), checked by `decide +kernel`;
    `acceptLiteral_fails` shows the printed 7.5 sentence corrected by the errata cannot be met.
  * `Misc` — collection types (5.1-5.8), Public visibility (5.6), the private-by-default note
    (7.1), B.3 / B.4 / B.11, identifier checks on the examples (3.1).
  * `Gaps` — paging with a page-size bound (5, B.9), Tombstones with timestamps (6.4, Example
    17), the form-encoded `proxyUrl` request (4.1), bounded recursion in client addressing
    (6.1), HTTP caching (6, 7), asynchronous delivery with retries and exponential back-off
    (7.1, B.7), rate limiting (B.7, B.8), sanitising markup (B.10), counters on Undo (6.10).
  * `Delivery` — every delivery POST of the reference server carries `object` / `target` as
    its type requires (7).

  Coverage, limits and observations: audit/semweb/coverage/activity-pub.md.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub
end Owl2Verify.SemWeb.Full.ActivityPub
