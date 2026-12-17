# Linked Data Notifications (with WebSub): Lean translation coverage

## Documents

- Linked Data Notifications, W3C Recommendation 2 May 2017, https://www.w3.org/TR/2017/REC-ldn-20170502/ (latest: https://www.w3.org/TR/ldn/; editors Capadisli, Guy). Saved: `$DATA/semweb-audit-scratch/full/ldn/src/ldn.html` (text copy `ldn.txt`). The status section records two in-place fixes (May 2017 diagram links, September 2017 a concept URI); the saved copy includes them. The "errata" link of the document points to the GitHub repository (https://github.com/w3c/ldn/), not to an errata list; no errata page was found, so none was saved.
- WebSub, W3C Recommendation, https://www.w3.org/TR/websub/. The task names the 2018 Recommendation; the URL now serves a later edition, "W3C Recommendation 02 June 2026" (https://www.w3.org/TR/2026/REC-websub-20260602/), which adds XSS mitigations (5.3.1 and 8.2: safe media type and `X-Content-Type-Options: nosniff` for the intent-verification answer). That saved edition is what is translated. Saved: `.../src/websub.html` (text `websub.txt`). Errata (linked from the document, https://websub.net/errata, redirecting to the GitHub `errata` folder): "No errata have been reported yet." Saved: `.../src/websub-errata.html`.
- Lean files: `LeanSemanticWeb/Specs/Ldn.lean` (umbrella) and `LeanSemanticWeb/Specs/Ldn/{Http,Discovery,Protocol,Receiver,Witness,Examples,WebSubCore,WebSubHub,WebSubExamples,WebSubRun}.lean`, namespace `LeanSemanticWeb.Specs.Ldn` (WebSub under `...Ldn.WebSub`). No other `LeanSemanticWeb` module is imported: the RDF model, the HTTP model and the small string helpers are defined locally (`Ldn.Http`). There is no earlier fragment module or audit report for LDN or WebSub, so every observation below is new.

## Summary

- Inventory: 171 items. LDN: 73 rows (43 full, 4 simplified, 7 parameter, 0 omitted, 19 informative); WebSub: 98 rows (67 full, 6 simplified, 13 parameter, 4 omitted, 8 informative); together 110 full, 10 simplified, 20 parameter, 4 omitted, 27 informative. One row per MUST / SHOULD / MAY clause or definition (a sentence with two obligations may have one row when one declaration covers both), one row per group of examples, one row per delegated specification. Most informative rows are non-normative sections (introductions, considerations, questionnaires, exit criteria, change logs).
- Lean: 3469 lines in 11 files; 133 theorems and 6 `example`s. Of the theorems, 47 are `decide +kernel` checks on executable models (the documents' examples and the WebSub run, files `Examples`, `WebSubExamples`, `WebSubRun`); the other 86 are general proofs.
- How the translation is organised. HTTP is an explicit parameter model: a request and a response are records whose header section is data (a list of name/value pairs, names compared case-insensitively); everything the documents delegate (media-type and `Link` header grammars, URI resolution and fragments, RDF parsing and serialisation, content negotiation, the "localhost / loopback" and "https" tests, `application/x-www-form-urlencoded`, `<link>` elements of HTML and feeds, HMAC) is a field of `Env` / `WEnv`, with the properties the documents rely on in `Env.WF` / `WEnv.WF`. Each MUST clause (and each SHOULD clause with checkable content) is a `Prop` over any sender request, any receiver given as a state machine (`ReceiverSys`), any consumer request, or over the WebSub requests and state changes. Executable reference implementations (discovery procedure, receiver, hub, subscriber) are proved to satisfy the clauses; `Ldn.Witness` shows the hypotheses of the receiver theorems can be met (non-vacuity).
- Main results: `discover_requests`, `discover_second`, `discover_fragment`, `discover_result` (3.1); `ref_conforms` (all 8 receiver MUST clauses) and `ref_should` (6 receiver SHOULD / expectation clauses) for every environment and configuration meeting the hypotheses; `witness_conforms`, `witness_should`; `ref_consumer_listing` (3.4); for WebSub `hub_accepts`, `hub_errors`, `hub_independent`, `processOne_failed`, `processOne_verified`, `applyVerified_resubscribe`, `applyVerified_unsubscribe`, `verification_shape`, `verified_iff`, `tick_enforces`, `lease_finite`, `distribution_shape`, `distribute_keeps`, `subscriber_acks`, `subscriber_ignores_bad_signature`, `signed_accepted`, `subscriber_confirms`, `subscriber_404`, `subscription_request_conforms`. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`; the main theorems depend at most on `propext`, `Classical.choice`, `Quot.sound`.
- The three most important limits, in plain words: (1) HTTP itself, RDF syntaxes (JSON-LD, Turtle, RDFa), URI resolution, content negotiation, the form encoding and HMAC are parameters; the reference header parsers used in the examples are simplified (no quoted commas or semicolons, no percent-decoding), and the examples' RDF "parser" is a table from the document's example bodies to graphs read off the text by hand. (2) Several clauses have more than one reading and are translated in one stated reading (what "accept" a JSON-LD notification means, what "a successful GET ... with the URIs of notifications" must list, "only one Inbox", the base URL of a POSTed payload, the WebSub "absence of Link headers"); the reading is in the Lean doc comment and in Observations. (3) Behaviour over time is coarse: WebSub time is a counter of seconds, retries and the subscriber's renewal duty are left to the caller, and the hub's request handling is synchronous with validation and verification done in a separate step (`processPending`); LDN's asynchronous processing (202) is modelled as a queue that is never drained.

## Coverage table

### Linked Data Notifications

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, 1, 1.1-1.3 | Introduction, overview, summary | - | informative | Non-normative prose; 1.3 restates 3.x, which is translated. |
| 1.4 | "An LDN Inbox is comparable to an LDP BasicContainer" | `ldpBasicContainer`, `ldpContainer` | informative | "Comparable to" is an explanatory comparison; it states no requirement. |
| 2 | RFC 2119 keywords; non-normative parts | - | informative | Editorial; every keyword is translated where it occurs. |
| 2.1 | Conformance classes: senders, receivers, consumers | `ConformanceClass`, `SenderConforms`, `ReceiverConforms`, `ConsumerGetsInbox` | full | |
| 3 | Protocol intro | - | informative | No formal content. |
| 3.1 | Inbox and target; discovery from any resource | `Attempt`, `discover`, `Strategy` | full | The target is an argument; any URL. |
| 3.1 | Item 1: HEAD or GET, `Link` header with rel `ldp:inbox` | `Mechanism.linkHeader`, `inboxFromLinks`, `Env.linkTargets` | full | Choice: only a 2xx response is read (the text is silent). Link parsing is `Env.parseLinks` (parameter). |
| 3.1 | Item 2: GET, RDF graph with `<target> ldp:inbox <inbox>` | `Mechanism.rdfBody`, `inboxFromBody`, `objIris`, `mem_objIris` | full | RDF parsing is `Env.parseRdf` (parameter); base is the request URL. |
| 3.1 | "may be carried out in either order, but if the first fails ... the second MUST be tried" | `SecondTriedIfFirstFails`, `discover_second` | full | With the exception the fragment SHOULD creates (Observation 1). |
| 3.1 | SHOULD omit Link discovery for URIs with fragments | `OmitsLinkForFragment`, `discover_fragment`, `Strategy.omitLinkForFragment` | full | |
| 3.1 | Note: the fragment is not part of the request; Link Inbox is for the URL without fragment | `RequestsWellFormed`, `discover_requests`, `disc_fragment_link` | full | |
| 3.1 | "A resource MUST advertise only one Inbox" | `AdvertisesOnlyOneInbox`, `disc_onlyOne` | simplified | Over a recorded set of responses of the resource; which responses belong to "a resource" is left to the caller (Observation 2). |
| 3.1 | One Inbox MAY be used by multiple resources | (no constraint) | full | Nothing in the model ties an Inbox to one target. |
| 3.1 | Discovery examples 1-6 | `disc_ex1` .. `disc_ex6`, `disc_ex2_bodyFirst`, `disc_none` | full | Example 4 is served at `/article4` because the document serves `/article` differently in Examples 1, 4 and 5 (Observation 16). |
| 3.1 | "Please see Social Web Protocols ..." | - | informative | Informative pointer. |
| 3.2 | MUST deliver through POST to the Inbox URL | `SenderPostsToInbox` | full | |
| 3.2 | Senders can expect 201 (with Location) or 202 | `SenderSuccess`; `R_Created`, `R_Queued` | full | Wording "Location Link header" (Observation 3). |
| 3.2 | MAY OPTIONS + Accept-Post; otherwise MUST JSON-LD with `Content-Type: application/ld+json` | `SenderBody`, `Env.acceptPostTypes` | full | `Accept-Post` list reading uses `parseCommaList` and `Env.parseMediaType`. |
| 3.2 | Content-Type MAY include a profile URI | `SenderBody` (only the essence is constrained), `send_ex_conforms` | full | |
| 3.2 | MAY include authentication headers or content | (headers are arbitrary data) | full | Permission; no constraint. |
| 3.2 | SHOULD NOT POST to localhost or a loopback IP | `SenderAvoidsLoopback`, `send_ex_noLoopback`, `send_localhost` | full | The host test is `Env.isLoopback` (parameter). |
| 3.2 | Sending example request and response | `send_ex_conforms`, `recv_first` | full | |
| 3.3 | MUST support GET and POST on the Inbox URL | `R_SupportsGetPost`, `ref_supportsGetPost` | full | Read as never 405 / 501. |
| 3.3 | "In LDP terms, an Inbox is a Container" | `ldpContainer` | informative | The MUST of this sentence is translated in the row for GET and POST; the second sentence only relates the Inbox to LDP terms and states no requirement. |
| 3.3.1 | Processed successfully: MUST 201 and Location = URL to retrieve the notification | `R_Created`, `ref_created` | full | Includes: the URL is then a notification of that Inbox. |
| 3.3.1 | Queued: MUST 202 with status information in the body | `R_Queued`, `ref_queued`, `recv_async` | full | "Information" read as a non-empty body. |
| 3.3.1 | SHOULD fail with 4xx when constraints are not met | `R_ConstraintsReject`, `ref_constraintsReject`, `recv_constraint` | full | Constraints are a receiver parameter (`ReceiverSys.constraintsOk`). |
| 3.3.1 | MUST accept JSON-LD with `application/ld+json` (MAY profile) | `R_AcceptsJsonLd`, `R_AcceptsJsonLdStrong`, `ref_acceptsJsonLd`, `ref_acceptsJsonLdStrong` | full | Two readings (Observation 5). |
| 3.3.1 | MAY accept other RDF types; SHOULD advertise them in `Accept-Post` on OPTIONS | `R_AdvertisesAcceptPost`, `ref_advertisesAcceptPost`, `recv_ex1` | full | |
| 3.3.1 | Receiver examples 1 and 2 | `recv_ex1`, `recv_ex2` | full | |
| 3.3.2 | GET on the Inbox MUST 200 with the notification URIs, subject to access (4xx as applicable) | `R_InboxListing`, `R_InboxDenied`, `ref_inboxListing`, `ref_inboxDenied` | full | Reading of what must be listed (Observation 7). |
| 3.3.2 | MAY list only the notifications the consumer can access | `R_InboxListing` (completeness only for readable ones) | full | |
| 3.3.2 | The Inbox MUST use `ldp:contains` | `R_InboxListing`, `listingGraph` | full | |
| 3.3.2 | Each notification MUST be an RDF source | `ReceiverSys.notifications` (type `Graph`) | full | By typing. |
| 3.3.2 | Non-RDF resources: the consumer MAY ignore them | `consumerReadNotification` | full | |
| 3.3.2 | GET on a notification MUST 200 subject to access (4xx as applicable) | `R_NotificationGet`, `ref_notificationGet` | full | |
| 3.3.2 | JSON-LD MUST be available for all resources | `R_JsonLdAvailable`, `ref_jsonLdAvailable` | simplified | "All resources" read as the Inbox and its notifications; checked for `Accept: application/ld+json` exactly (Observation 9). |
| 3.3.2 | Clients may prefer other types (RFC 7231 3.4) | `Env.negotiate`, `represent` | parameter | Negotiation algorithm is a parameter with `negotiate_mem`, `negotiate_jsonLd`, `negotiate_none`. |
| 3.3.2 | No `Accept`: JSON-LD or any format that "faithfully conveys the same information" | `R_NotificationFaithful`, `ref_notificationFaithful`, `Env.WF.roundTrip` | full | "Same information" = the parsed graph equals the stored graph (as sets). |
| 3.3.2 | Additional description of the Inbox MAY be returned | `RState.descr`, `listingGraph` | full | Additional `ldp:contains` triples are filtered out so the listing stays exact. |
| 3.3.2 | Note: no paging mechanism | - | informative | Non-normative; out of scope. |
| 3.3.2 | Receiver example 3 | `recv_ex3`, `consumer_ex` | full | |
| 3.3.3 | SHOULD verify the sender (four example mechanisms) | `R_VerifiesSender`, `ref_verifiesSender`, `ReceiverSys.canWrite` | simplified | The mechanism is a parameter; the clause says only verified senders get notifications created or queued. |
| 3.3.4 | SHOULD use constraints to filter notifications | `R_CreatedMeetsConstraints`, `ref_createdMeetsConstraints` | full | |
| 3.3.4 | Could implement access control on the Inbox | `RConfig.canWrite`, `RConfig.canRead` | parameter | |
| 3.4 | Consumers GET the Inbox URL | `ConsumerGetsInbox` | full | |
| 3.4 | Notification URIs MUST be discoverable through `ldp:contains` | `consumerListing`, `ref_consumer_listing` | full | A clause placed in the consumer section that only a receiver can meet (Observation 8). |
| 3.4 | SHOULD set `Accept`, including JSON-LD | `ConsumerSetsAccept`, `consumer_accept` | full | q-values ignored. |
| 3.4 | Fetching individual notifications at the consumer's discretion | `consumerReadNotification` | full | No constraint. |
| 3.4 | MAY authenticate; MAY fetch more; MAY check constraints | `constraintsOf` | simplified | Permissions; only the constraint lookup has formal content. |
| 3.4 | Notes: other subjects, relative IRIs, veracity | - | informative | Non-normative; see Observation 4. |
| 3.4 | Consumer example (GET a notification) | `consumer_accept` | informative | An example; non-normative (2: "examples ... are non-normative"). The consumer MUST on `Accept` is `consumer_accept`. |
| 4 | Payload MUST be JSON-LD unless another RDF syntax was negotiated | `PayloadConforms` (= `SenderBody`) | full | |
| 4 | Payload vocabulary deliberately not specified | (payload is any `Graph`) | full | |
| 4.1 | Payload examples 1, 3-6 (non-normative) | - | informative | Examples; non-normative (2). |
| 4.1 | Payload example 2 (= sending example) | `sendGraph` | informative | Example; non-normative (2). The graph is `sendGraph` in the Examples file. |
| 4.1 | "The receiver is expected to return all triples that were initially sent" | `R_NotificationFaithful`, `recv_ex2_base` | full | In a non-normative section (Observation 6). |
| 5.1 | Constraints announced by `Link` or body with `ldp:constrainedBy`; senders should comply | `constraintsOf`, `constraints_ex`, `R_ConstraintsReject` | full | The document has no example; `constraints_ex` is an illustration. |
| 5.2 | Target ownership | - | informative | Advice. |
| 5.3 | Subscribing to notifications out of scope | - | informative | Section 5 is non-normative; the sentence says only that subscribing is out of scope. WebSub is translated below. |
| 5.4 | Activity Streams 2.0 support | - | informative | Section 5 is non-normative; the sentence only points to another document. |
| 5.5 | Natural language content, `Accept-Language` | (headers are data) | informative | Advice; no formal content. |
| 5.6 | Check credentials before returning any other data | `AuthenticatesFirst` | informative | Section 5 is non-normative and the sentence uses lower-case "should" (Observation 10); `AuthenticatesFirst` states it as a predicate. |
| 5.6 | Token passing must be done over HTTPS | `TokenOverHttps` | full | Lower-case "must" in a non-normative section (Observation 10). |
| 5.7 | Security and privacy questionnaire | - | informative | No formal content. |
| A | Exit criteria | - | informative | Process; no requirement on implementations. |
| B, C, D | Acknowledgements, change log, references | - | informative | No formal content. |
| refs | Media types (RFC 7231 3.1.1.1) | `MediaType`, `Env.parseMediaType`, `refParseMediaType` | parameter | Reference parser simplified (no `;` inside quoted values). |
| refs | `Link` header (RFC 5988 / 8288) | `LinkValue`, `Env.parseLinks`, `refParseLinks` | parameter | Reference parser simplified (no `,` inside URIs or quoted values). |
| refs | URI resolution and fragments (RFC 3986) | `Env.resolve`, `Env.stripFragment`, `Env.hasFragment`, `Ex.resolveEx` | parameter | |
| refs | RDF syntaxes (JSON-LD, Turtle, RDFa) | `Env.parseRdf`, `Env.serialize`, `Env.WF.roundTrip`, `Env.WF.jsonLd_total` | parameter | |
| refs | HTTP methods, status codes, headers, messages | `Method`, `Status`, `is2xx` .. `is5xx`, `Headers`, `Request`, `Response` | full | Headers as data; protocol framing not modelled. |
| refs | `Accept-Post` (LDP 7.1) | `Env.acceptPostTypes`, `optionsResp` | parameter | The list of media types is the `Env` field `acceptPostTypes` (the media types a receiver accepts are LDP 7.1's `Accept-Post`); the header is built from it by `optionsResp`. |

### WebSub (secondary)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Topic | `Topic` | full | URL as string; scheme test via `Env.isHttps`. |
| 1 | Hub; "MAY implement its own policies" | `HubPolicy`, `HubState`, `handleSub`, `processPending`, `distribute` | full | |
| 1 | Publisher | `PublisherAdvertises`, `Role` | full | |
| 1 | Subscriber, identified by its callback URL | `SubscriberState`, `subscriberHandle`, `Callback` | full | |
| 1 | Subscription; key (topic, callback); leases | `Subscription`, `Subscription.key`, `Subscription.active`, `SubKey` | full | |
| 1 | Subscriber Callback URL | `Callback` | full | |
| 1 | Event | `Event` | simplified | The set of affected topics only; `distribute` is called per topic. |
| 1 | Content distribution notification / request | `Content`, `distributionRequest` | full | |
| 2 | High-level protocol flow | `WebSubRun` (`run_*`) | informative | Non-normative; the run follows it. |
| 3.1 | Conformance keywords | - | informative | Editorial. |
| 3.1.1.1 | Publisher MUST advertise topic and hub URLs | `PublisherAdvertises`, `ws_ex1_publisher` | full | |
| 3.1.1.2 | Subscriber MUST support each discovery mechanism in order | `discoverFrom`, `discover` | full | |
| 3.1.1.2 | MUST send a subscription request as described | `SubscriptionRequestWF`, `SubscriberExchangeConforms`, `subscription_request_conforms` | full | |
| 3.1.1.2 | MAY request a lease duration | `SubRequest.leaseSeconds` | full | |
| 3.1.1.2 | MAY include a secret; then MUST verify the signature | `subscriber_ignores_bad_signature`, `signed_accepted` | full | |
| 3.1.1.2 | MUST acknowledge content distribution with 2xx | `subscriber_acks` | full | Conflicts with 7 / 7.1.2 / exit criteria (Observation 12). |
| 3.1.1.2 | MAY unsubscribe | `Mode.unsubscribe`, `applyVerified_unsubscribe` | full | |
| 3.1.1.3 | Hub MUST accept requests with callback, mode, topic | `hub_accepts` | full | Unless the hub's own policy refuses (5.1.2 MAY). |
| 3.1.1.3 | Hub MUST accept requests with `hub.secret` | `hub_accepts`, `parseSubRequest`, `run_accept` | full | |
| 3.1.1.3 | MAY respect the requested lease | `HubPolicy.leaseFor` | parameter | |
| 3.1.1.3 | MUST allow re-requests of active subscriptions | `applyVerified_resubscribe`, `run_renew` | full | |
| 3.1.1.3 | MUST support unsubscription | `applyVerified_unsubscribe` | full | |
| 3.1.1.3 | MUST send distribution with the topic's content type | `distribution_shape` | full | |
| 3.1.1.3 | MAY reduce the payload to a diff | - | omitted | Section 7 describes no diff (Observation 17). |
| 3.1.1.3 | MUST send `X-Hub-Signature` if subscribed with a secret | `distribution_shape`, `run_distribution` | full | |
| 3.2.1-3.2.6 | CR exit criteria (definitions and feature list) | - | informative | Process (exit criteria of the Candidate Recommendation); no requirement on implementations. |
| 4 | Discovery identifies hub URL(s) and the topic's self URL | `Discovered`, `fromLinks` | full | |
| 4 | Publishers MUST implement at least one mechanism | `PublisherAdvertises` | full | |
| 4 | SHOULD: at least one `rel=hub` and exactly one `rel=self` Link header | `PublisherLinkHeadersShould` | full | |
| 4 | SHOULD: embedded `<link>` elements for XML feeds and HTML (RFC 5988 appendices) | `WEnv.embeddedLinks`, `WEnv.isFeedOrHtml` | parameter | |
| 4 | Note: place `<link>` only in the HTML head | `WEnv.embeddedLinks` | parameter | Head-only extraction is a property of the parameter. |
| 4 | Subscriber MUST: GET or HEAD; Link headers first; else embedded links for XML/HTML; stop at first match | `discoverFrom`, `discoveryReq`, `ws_ex1`, `ws_ex1_embedded` | full | Reading of "absence" (Observation 15). |
| 4 | Example 1 | `ws_ex1`, `ws_ex1_embedded`, `ws_ex1_publisher` | full | |
| 4.1 | The self URL should offer a single representation | `SelfSingleRepresentation` | informative | "it is important that" in a non-normative section; no MUST or SHOULD. `SelfSingleRepresentation` states it as a predicate. |
| 4.1 | Self URL chosen by `Accept` / `Accept-Language`; Examples 2-4 | `ws_ex2`, `ws_ex3`, `ws_ex4` | full | Example 4 layout (Observation 11). |
| 5 | Four parts of subscribing; unsubscription not validated with the publisher | `handleSub`, `processOne`, `processPending` | full | Periodic reconfirmation (OPTIONAL) not modelled. |
| 5.1 | POST to the hub URL, `application/x-www-form-urlencoded`, UTF-8 | `subscriptionHttpRequest`, `SubscriptionRequestWF` | full | UTF-8 read as absent or `utf-8` charset; encoding itself is a parameter (`WEnv.formEncode`). |
| 5.1 | `hub.callback`, `hub.mode`, `hub.topic` REQUIRED | `SubRequest`, `parseSubRequest`, `ws_parse` | full | |
| 5.1 | `hub.topic` MUST be the self URL found by discovery | `TopicIsSelf` | full | |
| 5.1 | `hub.lease_seconds`: positive decimal; hub MAY respect / default; MUST be ignored on unsubscription | `parsePositive`, `parseSubRequest`, `HubPolicy.leaseFor`, `ws_positive`, `ws_parse_more` | full | |
| 5.1 | `hub.secret`: SHOULD only over HTTPS; MUST be < 200 bytes | `SecretOverHttps`, `SecretShort`, `parseSubRequest`, `ws_parse_more` | full | A too-long secret is an error (400) in the reference hub. |
| 5.1 | Subscribers MAY add parameters and headers; hubs MUST ignore unknown parameters | `SubRequest.extra`, `parseSubRequest` | full | |
| 5.1 | Re-requests MUST override the state for the key, only once verified; failed verification leaves the state unchanged | `applyVerified`, `processOne_verified`, `processOne_failed`, `run_not_verified` | full | Cross-reference "Section 4.3" (Observation 13). |
| 5.1 | MAY use a new secret, or none, in a later subscription | `applyVerified` | full | |
| 5.1.1 | Topic and callback MAY use http or https | (URLs are strings) | full | No constraint. |
| 5.1.1 | Topic MUST be the advertised self URL; hubs MAY refuse otherwise | `TopicIsSelf`, `HubPolicy.accept` | full | |
| 5.1.1 | Hubs MUST decode non-reserved characters | `WEnv.formDecode` | parameter | Percent-decoding is part of the parameter. |
| 5.1.1 | Callback SHOULD be unguessable, HTTPS, unique, changed on renewal | `CallbacksGood`, `CallbackHttps` | parameter | HTTPS and uniqueness (not re-used for another hub, changed on renewal) are checked over the history of requests by `CallbacksGood`; "unguessable" is the explicit argument `unguessable`. |
| 5.1.1 | Callback query string MUST be preserved; new parameters appended with `&`; existing ones not overwritten | `appendQuery`, `run_verification_url`, `run_denied` | full | |
| 5.1.1 | Distribution POSTs to the callback URL including its query | `distributionRequest` (`url := s.callback`) | full | |
| 5.1.2 | MUST answer 202 when able to handle the request | `hub_accepts`, `run_accept` | full | |
| 5.1.2 | SHOULD verify and validate as soon as possible | - | omitted | Timing. |
| 5.1.2 | Errors MUST get 4xx or 5xx; SHOULD plain-text description | `hub_errors`, `errorResp` | full | |
| 5.1.2 | MAY reject callbacks or topics by policy | `HubPolicy.accept` | parameter | |
| 5.1.2 | The response MUST NOT depend on verification or validation | `ResponseIndependent`, `hub_independent` | full | |
| 5.1.2 | MAY redirect with 307/308; MUST include `Location` | `RedirectHasLocation`, `hub_redirect` | full | The reference hub never redirects. |
| 5.2 | Hub MAY validate (possibly with the publisher) | `HubPolicy.validate` | parameter | |
| 5.2 | Accepted: MUST verify intent | `processOne` | full | |
| 5.2 | Denied: MUST GET the callback with `hub.mode=denied`, `hub.topic`, optional `hub.reason` | `denialRequest`, `run_denied` | full | |
| 5.2 | MAY deny at any point; subscriber SHOULD then consider the subscription impossible | `subscriberHandle` (denied clears pending) | simplified | Later denial of an active subscription is not modelled in the hub. |
| 5.3 | Verification: GET the callback with `hub.mode`, `hub.topic`, `hub.challenge`, `hub.lease_seconds` (MUST when subscribing) | `verificationRequest`, `verificationParams`, `verification_shape` | full | |
| 5.3 | `hub.challenge` alphabet | `challengeChar`, `validChallenge`, `ws_challenge` | full | Typos in the character ranges (Observation 14). The reference hub's challenge generator is a parameter not proved to stay in the alphabet. |
| 5.3 | Lease measured from the time of the verification request | `applyVerified` (`now + lease`) | simplified | Verification time = processing time. |
| 5.3.1 | Subscriber MUST confirm a pending topic with 2xx and body = challenge; else MUST 404 | `subscriber_confirms`, `subscriber_404` | full | |
| 5.3.1 | Subscriber MUST use a safe media type (with 8.2: `nosniff`) | `confirmResp` | full | |
| 5.3.1 | Hub MUST treat 3xx/4xx/5xx, or a body other than the challenge, as failure | `verified`, `verified_iff` | full | |
| 5.3.1 | Hub MAY change the lease | `HubPolicy.leaseFor` | parameter | |
| 5.3.1 | Subscriber MUST re-request before the lease ends | `run_renew` | simplified | Shown on one renewal; not a property of the subscriber model. |
| 5.3.1 | Hubs MUST enforce lease expirations, MUST NOT issue perpetual leases | `tick`, `tick_enforces`, `lease_finite`, `distribute_active`, `run_expiry` | full | Leases are natural numbers, so finite by type. |
| 5.3 Note | GET for verification, POST for distribution | `subscriberHandle` | full | |
| 6 | Publisher MUST inform its hubs of updates; mechanism unspecified | `distribute` (called by the caller) | parameter | |
| 6.1 | Subscription migration by redirects | - | informative | Informative. |
| 7 | POST to the callback, body = payload, `Content-Type` of the topic, full contents | `distributionRequest`, `distribution_shape` | full | |
| 7 | Atom/RSS: MAY remove already-delivered entries | - | omitted | Feed formats not modelled (Observation 17). |
| 7 | MUST Link `rel=hub` (one or more) and `rel=self`; SHOULD combine into one header | `distributionLink`, `distribution_shape`, `run_distribution` | full | |
| 7 | Subscriber MUST NOT use these Link headers to identify the subscription | `subscriberHandle` (lookup by URL) | full | By construction; no separate theorem. |
| 7 | Callback MUST return 2xx for success; MAY 410; hub MAY terminate on 410; other codes are failures | `distribute`, `run_failures` | full | |
| 7 | Subscribers MUST NOT use redirects to move subscriptions | (redirects count as failures in `distribute`) | full | |
| 7 | SHOULD respond quickly; success = receipt | - | omitted | Timing. |
| 7 | Hub MUST ignore the response body | `distribute` (bodies unused) | full | By construction. |
| 7 | SHOULD retry up to self-imposed limits | `distribute` (failures reported) | simplified | Retries are the caller's. |
| 7 | MUST keep the subscription until the lease ends and keep delivering new updates to a failing subscriber | `distribute_keeps`, `run_failures` | full | |
| 7.1 | With a secret: MUST HMAC the body with the secret; `X-Hub-Signature: method=signature`, hex | `signatureValue`, `distributionRequest`, `distribution_shape`, `WEnv.hmac` | full | HMAC and hex encoding are a parameter. |
| 7.1.1 | Recognised algorithms sha1, sha256, sha384, sha512 | `Alg`, `Alg.name`, `Alg.ofName`, `Alg.ofName_name` | full | |
| 7.1.2 | Subscriber SHOULD recompute; MUST ignore a non-matching message; MAY still 2xx | `subscriberHandle`, `subscriber_ignores_bad_signature`, `signed_accepted`, `run_signature_ok`, `run_signature_bad` | full | |
| 7.1.2 | Signature protects only the payload, not headers | - | informative | Advice. |
| 8 | HTTPS strongly recommended | - | informative | Advice. |
| 8.1 | Discovery only in the HTML head may be prudent | `WEnv.embeddedLinks` | parameter | |
| 8.2 | Subscribers SHOULD favour HTTPS hubs, capability callbacks, use a secret | `CallbackHttps`, `SecretOverHttps` | simplified | Only scheme tests. |
| 8.2 | Hubs SHOULD use short leases (10 days default), random single-use challenges | `DefaultLeaseTenDays`, `default_lease_ten_days`, `SingleUseChallenges`, `HubPolicy.challenge` | parameter | Default lease 864000 s (10 days) is proved; single use is injectivity of `HubPolicy.challenge`; the randomness of the strings is the choice of that argument. |
| 8.2 | Subscribers MUST answer intent verification with a safe media type and `nosniff` | `confirmResp`, `subscriber_confirms` | full | New in the 2026 edition. |
| 8.2 | Subscribers SHOULD restrict `hub.challenge` (length, binary) | `ChallengeAcceptable`, `subscriberHandleR`, `subscriberHandleR_rejects`, `subscriberHandleR_accepts`, `challenge_length_rejected`, `challenge_binary_rejected` | full | A subscriber with a length limit and the `hub.challenge` alphabet (so no binary data) answers 404 to a verification request outside the limit, and as `subscriberHandle` otherwise. The limit is an argument. |
| 8.3 | Hub MUST use the exact callback; MUST sign if requested | `distribution_shape` | full | |
| 8.3 | Subscriber SHOULD validate; MUST use the stated method; discard failures | `subscriberHandle` (`parseSignature`) | full | |
| 8.3 | Without HTTPS, at least SHA-256 should be used | `AlgStrongEnough`, `default_alg_strong`, `HubPolicy.alg` | full | For a callback that is not HTTPS the hub's algorithm is not SHA-1; the default policy uses SHA-256. |
| 8.4, A, B, C | Questionnaire, acknowledgements, change log, references | - | informative | No formal content. |
| refs | Form encoding (HTML5 / URL Standard) | `WEnv.formDecode`, `WEnv.formEncode`, `WEnv.WF.form_roundTrip` | parameter | Example codec without percent-encoding. |
| refs | HMAC (RFC 2104 / 6151), FIPS 180-4 | `WEnv.hmac` | parameter | Examples use a toy keyed digest. |

## Validation

- LDN discovery examples 1 to 6: `disc_ex1`, `disc_ex1_one`, `disc_ex2` (Link header first fails, body tried), `disc_ex2_bodyFirst`, `disc_ex3`, `disc_ex4`, `disc_ex5` (fragment target: body only), `disc_ex6` (Turtle, `GET /` for `http://csarven.ca/#i`); `disc_fragment_link`, `disc_none`, `disc_onlyOne`. Expected Inbox URLs are those printed in the document.
- Sending example: `send_ex_conforms`, `send_ex_noLoopback`, `send_localhost`.
- Receiver examples 1 to 3: `recv_ex1` (exact `Allow` and `Accept-Post` values of the document), `recv_first` and `recv_ex2` (201 with `Location: http://example.org/inbox/5c6ca040`, then `.../92d72f00`), `recv_ex3` (200, JSON-LD, listing with exactly the two URLs); `recv_ex2_base`, `recv_415`, `recv_constraint`, `recv_async`.
- Consumer: `consumer_ex` (the listing of Receiver example 3, as printed, read through `ldp:contains`), `consumer_accept`.
- 5.1: `constraints_ex` (illustration; no example in the document).
- Non-vacuity: `wEnv_WF`, `wCfg_WF`, `witness_conforms`, `witness_should` (a length-prefixed graph encoding with a proved decoder meets `Env.WF`).
- WebSub Examples 1 to 4: `ws_ex1`, `ws_ex1_embedded`, `ws_ex1_publisher`, `ws_ex2`, `ws_ex3`, `ws_ex4` (self URLs `/feed.json`, `/feed.html`, `/feed-de.json` as printed).
- WebSub parameters: `ws_positive`, `ws_challenge`, `ws_parse`, `ws_parse_more`.
- WebSub run (reference hub against reference subscriber): `run_accept`, `run_verification_url`, `run_verified`, `run_not_verified`, `run_denied`, `run_distribution`, `run_signature_ok`, `run_signature_bad`, `run_failures`, `run_expiry`, `run_renew`. The expected values follow the text of 5.1 to 7.1 (parameter names and order, lease arithmetic of 5.3); the signature value comes from the toy HMAC parameter.
- No official test suite was used: the LDN test suite (https://linkedresearch.org/ldn/tests/) and websub.rocks are interactive services, not case files.

## Stated claims not proved

- LDN 1.4: an LDN Inbox "is comparable to an LDP BasicContainer" and LDN is "an easy-to-implement subset" of LDP. Not stated formally; the LDP translation is not imported.
- LDN 5.7 and WebSub 8.4 questionnaire answers (for example "Does this specification persist data to a user's local device? No."). No formal content.
- WebSub 7.1.2: "Using this technique along with HTTPS for subscription requests enables simple subscribers to receive authenticated content distribution requests ... without the need for subscribers to run an HTTPS server." A security claim about HMAC; HMAC is a parameter, so not provable here.
- WebSub 8.2 / 8.3 claims about XSS, Content-Security-Policy bypass, and SHA-1 weakness. Out of scope.
- WebSub 6.1: migration by redirect "works whether or not the publisher changes hubs". Not modelled (redirects are not followed by `discover`).

## Observations

1. "These may be carried out in either order, but if the first fails to result in an Inbox the second MUST be tried. Senders and consumers SHOULD omit the Link header discovery when specifically targeting URIs with fragment identifiers." (LDN 3.1). For a fragment target whose body yields no Inbox, the MUST asks for the Link header step that the SHOULD says to omit. Choice: `SecondTriedIfFirstFails` exempts this case; the reference procedure omits the Link step. Rating: narrow (ambiguity).
2. "A resource MUST advertise only one Inbox." (LDN 3.1). The Link header answers for the URL without fragment, so every fragment resource `u#a`, `u#b` "advertises" the Link Inbox of `u`, while its RDF body may name a different Inbox; content negotiation may also serve different representations. Which advertisements count is not stated. Choice: the clause is over a caller-chosen set of responses (`AdvertisesOnlyOneInbox`). Rating: narrow (ambiguity).
3. "Senders can expect a 201 Created (with a Location Link header) or a 202 Accepted" (LDN 3.2). `Location` is not a `Link` header; 3.3.1 says "the Location header". Choice: `Location` header. Rating: narrow (wording).
4. "This is also pertinent when the body of the notification uses relative IRIs." (LDN 3.4, Note). The sending examples post `"@id": ""`, which JSON-LD resolves against the document URL, i.e. the Inbox URL of the POST, while the consumer example shows a stored notification whose `@id` is its own URL. The base URL a receiver uses for a POSTed payload is not stated. Choice: a receiver parameter `ReceiverSys.postBase`; the reference receiver uses the minted notification URL (as LDP does), see `recv_ex2_base`. Rating: narrow (ambiguity).
5. "Receivers MUST accept notifications where the request body is JSON-LD, with the Content-Type: application/ld+json" (LDN 3.3.1). "Accept" can mean "does not refuse the media type" or "creates or queues the notification"; the second conflicts with the SHOULD to reject on constraints and with access control. Choice: both readings, the strong one conditioned on write access, parse success and constraints (`R_AcceptsJsonLd`, `R_AcceptsJsonLdStrong`). Rating: narrow (ambiguity).
6. "The receiver is expected to return all triples that were initially sent when such a notification is requested by a consumer." (LDN 4.1, non-normative section). No normative sentence requires the stored notification to be the posted graph; 3.3.2 only requires 200 and a faithful format of whatever the resource is. Choice: `R_NotificationFaithful` (stored graph returned) is a SHOULD-level clause; `recv_ex2_base` checks that the reference receiver stores what was sent. Rating: narrow (ambiguity).
7. "A successful GET request on the Inbox MUST return a HTTP 200 OK with the URIs of notifications, subject to the requester's access ... Receivers MAY list only URIs of notifications in the Inbox that the consumer is able to access." (LDN 3.3.2). Whether every accessible notification must be listed is not said in so many words. Choice: all readable notifications must be listed, and only notifications of the Inbox may be listed (`R_InboxListing`). Rating: narrow (ambiguity).
8. "The URIs of the notifications MUST be discoverable through the http://www.w3.org/ns/ldp#contains predicate of the Inbox URL" (LDN 3.4). A requirement in the consumer section that only the receiver can satisfy (it duplicates 3.3.2). Choice: translated as the consumer's reading (`consumerListing`) and proved for the reference receiver (`ref_consumer_listing`). Rating: narrow (placement).
9. "The JSON-LD content type MUST be available for all resources" (LDN 3.3.2). "All resources" is not delimited (Inbox, notifications, the target?). Choice: the Inbox and its notifications, checked for requests that ask for JSON-LD only. Rating: narrow (ambiguity).
10. "Authentication involving token passing must be done over HTTPS." (LDN 5.6). Section 5 is non-normative ("Normative requirements ... are called out in the section ... most applicable"), so this lower-case "must" carries no conformance weight. Choice: `TokenOverHttps` as a predicate, not part of any conformance bundle. Rating: narrow (ambiguity).
11. "Example 4" of WebSub 4.1 prints a blank line between `Content-type: application/json` and the `Link` lines, so read literally the `Link` lines are part of the body. Choice: the example server sends them as headers (`ws_ex4`). Rating: narrow (example).
12. "MUST acknowledge a content distribution request with an HTTP 2xx status code." (WebSub 3.1.1.2) against "The subscriber's callback URL MAY return an HTTP 410 code to indicate that the subscription has been deleted" (7), "Subscribers MAY still acknowledge this request with a 2xx response code" (7.1.2, implying they may also not), the exit-criteria feature "The Subscriber rejects the distribution request if the signature does not validate" (3.2.6), and change-log B.2 "Allow subscribers to reject invalid signatures with response codes other than 2xx". The normative conformance item forbids what 7 and 7.1.2 allow. Choice: the reference subscriber answers 2xx whenever it has the subscription (`subscriber_acks`), 410 when it has none, and ignores bad signatures with 200. Rating: possible defect in normative text.
13. "MUST override the previous subscription state ... but only once the action is verified (Section 4.3)" (WebSub 5.1); "(See Section 3 )" in 5.1.1 and "(Section 3)" in 7 for discovery. Intent verification is Section 5.3 and discovery is Section 4; the numbers are left from an older numbering. Choice: read as 5.3 and 4. Rating: narrow (cross-reference).
14. "This random string MUST only consist of characters in the set [#x2B] | [#2D-#x39] | [#x3D] | [#41-#x5A] | [#x5F] | [#x61-#x7A]." (WebSub 5.3). Two range bounds lack the `x` of the hexadecimal notation. Choice: all bounds hexadecimal (`challengeChar`). Rating: narrow (notation).
15. "In the absence of HTTP Link headers, and if the topic is an XML based feed or an HTML page, subscribers MUST check for embedded link elements." (WebSub 4). If the Link headers give a hub but no self (or the reverse), the text neither stops nor falls back clearly; "the first match" is not defined. Choice: any `hub` or `self` Link header counts as presence, and discovery then needs both from the headers (`discoverFrom`). Rating: narrow (ambiguity).
16. The LDN discovery examples serve `GET /article` with three different bodies (Examples 1, 4, 5 use the same URL with a Link header, a `<link>` element and an RDFa `property` on `#results`). Choice: Example 4 is served at `/article4` in the example server. Rating: narrow (example).
17. "MAY reduce the payload of the content distribution to a diff of the contents for supported formats as described in Content Distribution." (WebSub 3.1.1.3; also 3.2.3). Section 7 describes no diff: it requires "the full contents of the topic URL" and allows only removing already-delivered Atom entries or RSS items. Choice: the reference hub always sends the full content; the diff is omitted. Rating: narrow (ambiguity).
