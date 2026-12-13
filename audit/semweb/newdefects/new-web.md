# ActivityPub, Activity Streams, LDN (WebSub), LD Patch, LWS, Solid (ACP, WAC, Protocol), TREE/LDES, Content Negotiation by Profile: audit of translation observations

## Summary

22 observations (prefix NWX). Verdicts: CONFIRMED-NORMATIVE 2, CONFIRMED-NARROW 14, KNOWN 5, REFUTED 1, ALREADY AUDITED 0.
Impact classes: UNIFORM-REPAIR 4, DIVERGENT-CONSTRUCTED 1, FOLLOWS-TEXT 3, NOT-TESTED 14, WRONG-OR-DIVERGENT-REAL 0, NO-EFFECT 0.
Most documents here are drafts or community reports (LWS drafts of Nov/Dec 2026, Solid CG drafts of 2022 and 2024, TREE CG draft of June 2025, Conneg-by-Profile WD of Nov 2026, LD Patch is a 2015 WG Note); ActivityPub, Activity Streams and WebSub are Recommendations.

What matters most:
- NWX-13 (ACP 0.9.0, 6.4): read literally, a Policy that has only `acp:allOf` Matchers is never satisfied. The only two engines checked (the `@solid/access-control-policy` JS library, run; the Rust `acp` crate, source read) both deviate from the literal text and accept it. The spec's own pseudocode also returns false for it, through a typo (`anyOfMatchers === 0` compares a Set with 0). Still present in the current published text.
- NWX-15 (Solid Protocol N3 Patch, blank nodes): already fixed in the editor's draft (solid/specification PR 711, merged 11 Apr 2025), still in the published 12 May 2024 report; Community Solid Server 7.3.1 still follows the old text (422).
- NWX-16: Community Solid Server 7.3.1 accepts a PUT that removes every `acl:Control` authorization from the root ACL (205), and the root ACL then answers 401 to everyone: the server obeys "MUST create or update" and breaks the WAC rule for the root ACL.
- NWX-17 (TREE 6): two sentences of the same section give "each value" and "some value" semantics for multi-valued `tree:path`; no installable client evaluates this, so only the text review stands.
- One observation (NWX-10) is refuted: the LWS working group minutes show that a Link header on 401 responses is intended.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NWX-1 | `activity-pub` Obs 1; ActivityPub (W3C Recommendation), section 7.5 Follow Activity | On receiving an Accept the server adds the actor to the object actor's Followers Collection: wrong server and wrong collection (should be Following) | KNOWN | W3C wiki ActivityPub errata; REC text unchanged | UNIFORM-REPAIR |
| NWX-2 | `activity-pub` Obs 2; ActivityPub, section 5.3 Followers Collection | Followers collection described as everyone who sent a Follow, contradicting Reject (7.5) | KNOWN | W3C wiki ActivityPub errata; REC text unchanged | UNIFORM-REPAIR |
| NWX-3 | `activity-pub` Obs 3; ActivityPub, sections 6.9, 6.11 and 7.1.1 | MUST deliver all outbox activities versus SHOULD NOT deliver Block to its object | KNOWN | W3C wiki ActivityPub errata (SHOULD plus MAY filter); REC text unchanged | NOT-TESTED |
| NWX-4 | `activity-pub` Obs 6; ActivityPub, section 6.3.1 Partial Updates | JSON null means remove the field, but JSON-LD processing drops null | KNOWN | W3C wiki ActivityPub errata; REC text unchanged | DIVERGENT-CONSTRUCTED |
| NWX-5 | `activity-streams` Obs 2; Activity Streams 2.0 Core, sections 9.1 and 4.1 | Conforming documents must include Activity Vocabulary terms, but all properties are optional | CONFIRMED-NARROW | No report found | NOT-TESTED |
| NWX-6 | `activity-streams` Obs 3; Activity Streams 2.0 Core, sections 1.2, 9.1 and Appendix B | AS1 terms are SHOULD NOT in 1.2 but deprecated syntax is must-not in 9.1 | CONFIRMED-NARROW | No report found | NOT-TESTED |
| NWX-7 | `ldn` Obs 12; WebSub (W3C Recommendation 2 June 2026), sections 3.1.1.2, 7 and 7.1.2 | Subscriber MUST acknowledge with 2xx, but 410 and rejecting an invalid signature are allowed elsewhere | CONFIRMED-NARROW | No report found; change log B.2 shows the relaxation was intended | NOT-TESTED |
| NWX-8 | `ld-patch` Obs 1; Linked Data Patch Format (W3C Working Group Note), section 4.3.1 Bind | Text says the bound node is _:b2, the example node is _:b1 | ALREADY AUDITED (NQSX-9): same passage of the same document, reached independently with verdict CONFIRMED-NARROW | No report found; Note, not maintained | NOT-TESTED |
| NWX-9 | `ld-patch` Obs 2; Linked Data Patch Format, section 4.3.9 | Text removes _:b2 to get an equivalent graph; that changes the graph, removing _:b1 does not | CONFIRMED-NARROW | No report found; Note, not maintained | NOT-TESTED |
| NWX-10 | `lws` Obs 4; Linked Web Storage Protocol 1.0 (Working Draft 3 Dec 2026), sections 5.1.2 and 8.1.1 | Storage Link header on all GET/HEAD responses versus on relevant responses | REFUTED | LWS minutes of 10 Nov 2025 show the Link on 401 is intended | NOT-TESTED |
| NWX-11 | `lws` Obs 11; LWS OpenID suite and LWS CID suite (Working Drafts), section 5 | With a pre-existing trust relationship there is no subject document, yet later MUST steps use it | CONFIRMED-NARROW | No report found | NOT-TESTED |
| NWX-12 | `lws` Obs 12; LWS CID authentication suite (Working Draft 16 Nov 2026), section 5 | kid must select a verification method via CID 3.3, which needs a URL, but kid is not a URL | CONFIRMED-NARROW | No report found | NOT-TESTED |
| NWX-13 | `solid-auth` Obs 1; Access Control Policy (Solid CG draft 0.9.0), section 6.4 Satisfied Policy | A Policy with only allOf Matchers can never be satisfied by the literal iff text | CONFIRMED-NORMATIVE | No report found; text and pseudocode unchanged in the current published version | UNIFORM-REPAIR |
| NWX-14 | `solid-wac` Obs 5; Web Access Control (Solid CG draft, 12 May 2024), section on the WAC-Allow header | Closed access-mode grammar versus "ignore on mismatch" and "continue on unrecognised modes" | CONFIRMED-NARROW | Related open issue web-access-control-spec 82 (marked in the document) | UNIFORM-REPAIR |
| NWX-15 | `solid-wac` Obs 7; Solid Protocol (CG draft, 12 May 2024), section on N3 Patches | MUST NOT contain blank nodes versus step 7 creating fresh blank nodes | KNOWN | Fixed in solid/specification PR 711, merged 11 Apr 2025 | FOLLOWS-TEXT |
| NWX-16 | `solid-wac` Obs 10; Web Access Control section 3.2 and Solid Protocol section on auxiliary resources | Root ACL must keep a Control authorization versus PUT/PATCH on an auxiliary resource MUST update it | CONFIRMED-NARROW | No report found | FOLLOWS-TEXT |
| NWX-17 | `tree-ldes` Obs 1; TREE hypermedia specification (CG draft, 20 June 2025), section 6 | Multi-valued tree:path: every value must satisfy, versus at least one value must | CONFIRMED-NORMATIVE | No report found; text unchanged in the current draft | NOT-TESTED |
| NWX-18 | `tree-ldes` Obs 5; TREE hypermedia specification, section 8.1.3 | SubstringRelation must conform to SUBSTR, but the meaning is contains | CONFIRMED-NARROW | Text came in with TREEcg/specification issue 116 (open); no report of the mismatch | NOT-TESTED |
| NWX-19 | `tree-ldes` Obs 11; Linked Data Event Streams (LDES 1.0.0, 9 May 2026), sections 3 and 3.1 | Input IRI may denote an overview page, but neither initialization pattern matches a typical one | CONFIRMED-NARROW | No report found; text unchanged in the current release | FOLLOWS-TEXT |
| NWX-20 | `conneg-profile` Obs 2; Content Negotiation by Profile (W3C Working Draft 20 Nov 2026), sections 7.1 and 8.2 | Dimensions negotiated independently versus profile conformance outranks other dimensions | CONFIRMED-NARROW | No report found | NOT-TESTED |
| NWX-21 | `conneg-profile` Obs 3; Content Negotiation by Profile, section 8.3.1.2 and appendix A.2 | QSA profile is declared a profile of QSA Alternate Keywords, but the latter has an extra MUST | CONFIRMED-NARROW | No report found | NOT-TESTED |
| NWX-22 | `conneg-profile` Obs 11; Content Negotiation by Profile, section 8.3.4 | Identifier written conneg/altr in one place and connegp/altr everywhere else | CONFIRMED-NARROW | No report found | NOT-TESTED |

## Details

### NWX-1: Accept of a Follow adds to the wrong collection on the wrong server
- Source observation: `activity-pub` coverage, Obs 1.
- Status: W3C Recommendation 23 Jan 2018; section 7.5 is normative.
- Spec text (activitypub.txt, 7.5): "In the case of receiving an Accept referencing this Follow as the object, the server SHOULD add the actor to the object actor's Followers Collection."
- Review: An Accept is sent by the object actor's server and received by the follower's server, which does not host the object actor's followers collection. Section 7.6 (same document) says the receiver "SHOULD add the actor to the receiver's Following Collection". The 7.5 paragraph therefore describes a side effect no receiver can perform. The reading is not a translator's invention: the W3C errata page says the same. Verdict KNOWN (not fixed in the Recommendation, errata only).
- Lean: `acceptLiteral_fails` models the literal reading; faithful.
- Prior knowledge: errata saved in errata.txt, "In section 7.5 "Follow Activity", the second paragraph erroneously describes processing requirements for receiving an Accept activity ... One possible correction is to simply remove the second paragraph of section 7.5." Page: https://www.w3.org/wiki/ActivityPub_errata
- Minimal input: none (a server run needs MongoDB).
- Implementations: activitypub-express 4.4.2, source read, not executed (needs MongoDB). Decisive lines in `outputs/NWX-1.activitypub-express-source.txt`: "// follow accept side effects: add to followers, publish updated followers". The server adds the follower to its own followers collection when its own actor posts the Accept to the outbox, and handles an inbox Accept as a Following update.

| Tool | Version | Result |
|---|---|---|
| activitypub-express (source read) | 4.4.2 | adds to followers at Accept-in-outbox, not on receiving an Accept |

- Field evidence: none beyond the errata.
- Impact class: UNIFORM-REPAIR (one implementation, source only). Affects implementers who read 7.5 literally.

### NWX-2: Followers collection "everyone who has sent a Follow"
- Source observation: `activity-pub` Obs 2.
- Status: Recommendation, section 5.3 normative.
- Spec text (activitypub.txt, 5.3): "This is a list of everyone who has sent a Follow activity for the actor, added as a side effect."
- Review: contradicts 7.5 "In the case of a Reject, the server MUST NOT add the actor to the object actor's Followers Collection." Errata correct it. Verdict KNOWN.
- Lean: not needed beyond the choice recorded.
- Prior knowledge: https://www.w3.org/wiki/ActivityPub_errata ("not everyone who sends a Follow activity will be in the list of followers").
- Implementations: same source as NWX-1 (follower added to the followers collection only in `acceptFollow`), `outputs/NWX-2.activitypub-express-source.txt`.

| Tool | Version | Result |
|---|---|---|
| activitypub-express (source read) | 4.4.2 | follower added at Accept only |

- Impact class: UNIFORM-REPAIR (one implementation, source only).

### NWX-3: MUST deliver all outbox activities versus Block
- Source observation: `activity-pub` Obs 3.
- Spec text (activitypub.txt, 6.9): "Servers SHOULD NOT deliver Block Activities to their object." and (6.11) "Federated servers MUST perform delivery on all Activities posted to the outbox according to outbox delivery."; 7.1.1: "the server MUST target and deliver to:".
- Review: The 6.11 MUST is unconditional, 6.9 is a SHOULD NOT about one type: a server can follow neither strictly. The errata rewrite 6.11 and 7.1.1 to SHOULD plus "Servers MAY filter activities for privacy, abuse mitigation, or other reasons." Verdict KNOWN, REC unchanged.
- Lean: both readings encoded; faithful.
- Prior knowledge: https://www.w3.org/wiki/ActivityPub_errata
- Implementations: activitypub-express 4.4.2 source: the outbox `block` case only stores the Block in a blocked collection (`outputs/NWX-3.activitypub-express-source.txt`); delivery code was not examined, so no claim on delivery.
- Impact class: NOT-TESTED (delivery behaviour not run; needs a federated pair with MongoDB).

### NWX-4: null removes a field, but JSON-LD drops null
- Source observation: `activity-pub` Obs 6.
- Spec text (activitypub.txt, 6.3.1): "A special exception is for when the value is the json null type; this means that this field should be removed from the server's representation of the object."
- Review: ActivityPub requires AS2 JSON-LD documents; compaction and expansion discard null, so a server working on processed JSON-LD never sees the null. Normative section, observable consequence, but the errata already propose deleting the sentence. Verdict KNOWN.
- Lean: `partialUpdate` and `partialUpdateErrata`; faithful.
- Prior knowledge: https://www.w3.org/wiki/ActivityPub_errata ("a mechanism for removing properties of an object by setting their values to null is defined. However, for JSON-LD, null values are elided from the compact representation").
- Minimal input: `cases/nwx-4-5-6-jsonld-as2.cjs` (the first case).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| jsonld.js (expand, compact with the saved AS2 context) | 9.0.0 | the `summary` member with value null is absent after expansion and after compaction |
| activitypub-express (source read) | 4.4.2 | Update is stored with full replacement (`updateObject(object, actor.id, true)`), no partial-update or null handling |

  Decisive line (`outputs/NWX-4.jsonld.js.txt`): `compacted: {"@context":"https://www.w3.org/ns/activitystreams","type":"Update","actor":"https://a.example/u","object":{"id":"https://a.example/n1","content":"x"}}` from an input whose object contained `"summary":null`.
- Field evidence: none searched beyond the errata.
- Impact class: DIVERGENT-CONSTRUCTED: a server that passes bodies through a JSON-LD processor cannot meet the text; a server reading raw JSON can (not run).

### NWX-5: "must include properties from the Activity Vocabulary" versus all properties optional
- Source observation: `activity-streams` Obs 2.
- Status: W3C Recommendation 23 May 2017; section 9 is normative.
- Spec text (core.txt, 9.1): "Conforming documents must include properties and types from the Activity Vocabulary." Against (4.1): "All properties are optional (including the id and type)."
- Review: The conformance sentences use lowercase "must", while the key-word paragraph only gives RFC 2119 meaning to capitals. The document's test suite (`test/simple0001.json` is `{}`, `simple0003.json` is only an id) accepts empty documents, so the intended reading is that the sentence constrains documents that use other vocabularies. Normative weight is weak and the intended reading is clear. Verdict CONFIRMED-NARROW.
- Lean: translated as a rule on root nodes; the Lean choice is a reading, not proof of a defect.
- Prior knowledge: errata.md saved has no entry; a web search found no issue.
- Implementations: not tested. A JSON-LD processor run (jsonld.js 9.0.0) on `{}` does not exercise a conformance check, so no claim is made.
- Impact class: NOT-TESTED (no conformance validator found).

### NWX-6: SHOULD NOT (1.2) versus must not (9.1) for AS1 terms
- Source observation: `activity-streams` Obs 3.
- Spec text (core.txt, 1.2): "The terms displayName, verb, title and objectType should be treated as reserved terms that SHOULD NOT be used within Activity Streams 2.0 documents." (9.1): "Conforming documents must not include deprecated or obsolete syntax from Activity Streams 1.0." (Appendix B, non-normative): "While the upstreamDuplicates and downstreamDuplicates properties MAY continue to be used, implementations SHOULD avoid them."
- Review: A document using `displayName` is allowed by one sentence (SHOULD NOT) and excluded by another (must not, lowercase), but "deprecated syntax" is not defined as exactly those terms. Appendix B is explicitly non-normative. Mild strength mismatch; no conformance test depends on it. Verdict CONFIRMED-NARROW.
- Lean: choice recorded; no theorem needed.
- Prior knowledge: none found.
- Implementations: not tested.
- Impact class: NOT-TESTED.

### NWX-7: subscriber MUST answer 2xx versus 410 and rejecting bad signatures
- Source observation: `ldn` Obs 12 (text from WebSub, which LDN uses).
- Status: W3C Recommendation 2 June 2026 (same text as 2018 REC as far as the searched mirrors show).
- Spec text (websub.txt, 3.1.1.2): "MUST acknowledge a content distribution request with an HTTP 2xx status code." Against section 7: "The subscriber's callback URL MAY return an HTTP 410 code to indicate that the subscription has been deleted", and exit-criteria item "The Subscriber rejects the distribution request if the signature does not validate." and change log B.2: "Allow subscribers to reject invalid signatures with response codes other than 2xx".
- Review: The conformance list is a summary; section 7 says the callback URL MUST return a 2xx response code "to indicate a success", so the 2xx MUST means "on success". The B.2 change log shows the relaxation was deliberate. A literal reader of 3.1.1.2 still gets a conflict, so CONFIRMED-NARROW.
- Lean: `subscriber_acks` models the reference subscriber; not a proof of the defect.
- Prior knowledge: web search for a GitHub issue found none; GitHub API was rate limited for the whole machine, so the tracker was not searched directly.
- Implementations: not tested (no installable hub plus subscriber pair tried).
- Impact class: NOT-TESTED.

### NWX-8: LD Patch Bind text names _:b2, example node is _:b1
- Source observation: `ld-patch` Obs 1. Editorial.
- Status: W3C Working Group Note 28 July 2015; the Note is not a standard.
- Spec text (ldpatch.txt, 4.3.1): "in order to identify the RDF Term to which this variable will be bound to – i.e. _:b2 in the target graph." In Example 1 the node with `schema:url <https://www.w3.org/2012/ldp/wiki/F2F5>` is `_:b1`.
- Review: Typo; examples agree among themselves. Verdict CONFIRMED-NARROW. Current /TR/ldpatch/ is the same Note (fetched).
- Lean: `Examples1.example20` expects `_:b1`; faithful.
- Prior knowledge: none found.
- Implementations: no LD Patch implementation on npm or tried on PyPI (`npm search ldpatch` empty).
- Impact class: NOT-TESTED.

### NWX-9: LD Patch 4.3.9 removes _:b2 instead of _:b1
- Source observation: `ld-patch` Obs 2. Editorial.
- Status: Note, as above.
- Spec text (ldpatch.txt, 4.3.9): "Indeed, if we remove _:b2 and all its triples from the graph above, the resulting graph would be semantically equivalent to the original graph."
- Review: In Example 24, `_:b1` is the ambiguous node. Removing `_:b2` loses the `schema:workLocation` arc (and `_:b3`), so the result is not equivalent. Removing `_:b1` leaves a graph that is simple-equivalent (map `_:b1` to `_:b2`). Checked by hand; the Lean proofs agree. Verdict CONFIRMED-NARROW.
- Lean: `example24_remove_b1`, `example24_remove_b2_not_equivalent`; faithful.
- Prior knowledge: none found.
- Impact class: NOT-TESTED (no implementation; pure editorial).

### NWX-10: Link header on all GET/HEAD responses (5.1.2) versus "relevant responses" (8.1.1)
- Source observation: `lws` Obs 4.
- Status: W3C Working Draft 03 December 2026; the section 5.1.2 sentence is normative. Re-fetched from https://www.w3.org/TR/lws10-core/: same text.
- Spec text (lws10-core.txt, 5.1.2): "All responses to GET and HEAD requests targeting storage resources MUST include a Link header whose target is the canonical URI of the storage" and (8.1.1) "Storage: Servers MUST include a Link header with rel="https://www.w3.org/ns/lws#storage" on relevant responses."
- Review: The translator worries that "all responses" discloses the storage to unauthenticated clients on 401/403. The working group minutes of 10 Nov 2025 discuss exactly this and lean towards putting the link on 401 responses so that unauthenticated clients can discover the storage (acoburn: "We could have this link header be in the spec and explicitly require it be returned on a 401."; chair heard consensus, though the minutes name the relation storageDescription and no formal resolution). The draft also says discovery uses "Link headers and WWW-Authenticate headers on 401 responses". So the literal reading is the intended one and 8.1.1 is just a looser summary. Verdict REFUTED.
- Lean: `lws` translation takes successful responses only; that choice is the translator's, not the document's.
- Prior knowledge: https://www.w3.org/2025/11/10-lws-minutes.html
- Impact class: NOT-TESTED (no LWS implementation available).

### NWX-11: trust relationship case undefined in the credential validation
- Source observation: `lws` Obs 11.
- Status: Working Drafts (OpenID suite 03 Dec 2026, CID suite 16 Nov 2026); section 5 normative; both re-fetched from w3.org/TR and unchanged.
- Spec text (lws10-authn-ssi-cid.txt, 5): "In the absence of a pre-existing trust relationship, the verifier MUST dereference the sub (subject) claim in the authentication credential." followed by "The verifier MUST use the kid (key ID) value from the signed JWT header to identify a verification method from the subject's controlled identifier document." (The OpenID suite, lws10-authn-openid.txt: "In the absence of a pre-existing trust relationship, the validator MUST dereference the sub (subject) claim in the authentication credential.")
- Review: With a trust relationship the document is never fetched, yet the following MUSTs refer to it. The intended behaviour of the trusted path is not written. A careful reader would see an underspecified branch, with an obvious reading (steps that need the document apply when there is one). Verdict CONFIRMED-NARROW.
- Lean: choices recorded; not a proof.
- Prior knowledge: no issue found (web search only; GitHub API rate-limited).
- Impact class: NOT-TESTED (no implementation).

### NWX-12: kid is not a verification-method URL
- Source observation: `lws` Obs 12.
- Status: Working Draft 16 Nov 2026, normative.
- Spec text (lws10-authn-ssi-cid.txt, 5): "The verifier MUST use the kid (key ID) value from the signed JWT header to identify a verification method from the subject's controlled identifier document. This process is described in [CID-1.0] Section 3.3."
- Review: CID 1.0 section 3.3 (fetched from https://www.w3.org/TR/cid-1.0/) takes a verification method identifier: "If vmIdentifier is not a valid URL, an error MUST be raised". The suite's own Example 1 has `"kid": "c1f52577"`, not a URL, and Example 2 has the method id `https://id.example/agent#c1f52577`. The mapping (kid to fragment or to publicKeyJwk.kid) is not stated; no verification relationship is named. The literal chain fails on the document's own example; the intended reading is obvious. Verdict CONFIRMED-NARROW.
- Lean: `selectVm` parameter; faithful as a modelling choice.
- Prior knowledge: none found.
- Impact class: NOT-TESTED.

### NWX-13: Satisfied Policy needs an anyOf Matcher
- Source observation: `solid-auth` Obs 1.
- Status: Access Control Policy Version 0.9.0, 2022-05-18, a Solid Community Group draft. Its conformance section: "All assertions, diagrams, examples, pseudocode and notes are non-normative ... Everything else is normative." The "MUST be satisfied if and only if" list is normative; the example and pseudocode are not. Re-fetched from https://solidproject.org/TR/acp: same version, same text, pseudocode unchanged.
- Spec text (acp.txt, 6.4): "A Policy MUST be satisfied if and only if: it references at least one Matcher via an acp:allOf or acp:anyOf property; and, all of its acp:allOf Matchers are satisfied; and, at least one of its acp:anyOf Matchers is satisfied; and, none of its acp:noneOf Matchers are satisfied."
- Review: Read literally, a Policy without `acp:anyOf` Matchers is never satisfied (the third condition is false on an empty set), and the first condition ("allOf or anyOf") becomes redundant. Section 4.3.1 (example) describes a Policy with only allOf Matchers B and C that allows Read when both are satisfied; the pseudocode comment says "the policy is satisfied if it has an 'all of' condition and no 'any of' condition". The normative sentence therefore contradicts the document's examples and both engines checked. Additional finding: the pseudocode return `policy.allOfMatchers.size !== 0 && policy.anyOfMatchers === 0` compares a Set with 0 and is always false, so even the pseudocode never accepts an allOf-only Policy. Verdict CONFIRMED-NORMATIVE (observable difference on a concrete input, between the text and the implementations).
- Lean: `PolicyReading`, `literal_needs_anyOf`, `ex431_literal`, `ex431_intended`; faithful.
- Prior knowledge: searched web and issue lists; no report found of this sentence. Related: solid/authorization-panel issues are not searched via API (rate limit).
- Minimal input: `cases/nwx-13-acp.mjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| @solid/access-control-policy (JS, run) | 1.0.0 | allOf-only Policy {B,C} with both matching: true (satisfied) |
| literal reading of 6.4 (transcribed in the case file) | n/a | false |
| pseudocode of 6.4.2 (transcribed verbatim) | n/a | false |
| acp (Rust crate, source read at docs.rs, engine.rs) | 0.1.0 | `Ok(policy.has_any(&ns::acp::allOf) && !policy.has_any(&ns::acp::anyOf))`, i.e. allOf-only is satisfied |

  Decisive lines (`outputs/NWX-13.access-control-policy.txt`): `allOf-only {B,C}, both match      -> true` and `LITERAL 6.4 text, allOf-only {B,C} -> false` and `PSEUDOCODE 6.4.2, allOf-only {B,C} -> false`.
- Field evidence: the JS library's own doc comment for applyPolicy says a policy applies when its allOf matchers all match and its anyOf matchers (if any) one matches; no user report found.
- Impact class: UNIFORM-REPAIR (both engines deviate from the literal text in the same sensible way; only two engines, one run).

### NWX-14: WAC-Allow grammar closes the access modes, text says to continue past unknown modes
- Source observation: `solid-wac` Obs 5.
- Status: Web Access Control, Draft Community Group Report 12 May 2024; the ABNF and the parsing sentences are normative. Re-fetched https://solidproject.org/TR/wac: same version.
- Spec text (wac.txt): `access-mode      = "read" / "write" / "append" / "control"` and "When the received message fails to match an allowed pattern, clients MUST ignore the received WAC-Allow header-field. When unrecognised access parameters (such as permission groups or access modes) are found, clients MUST continue processing the access parameters as if those properties were not present."
- Review: An unrecognised mode fails the ABNF, so the first rule discards the header; the second rule asks to process the rest. The document itself carries a marked issue: "Issue: WAC-Allow Access Modes — Allow any access mode issues/82", an open issue (https://github.com/solid/web-access-control-spec/issues/82) about relaxing the grammar. The tension is real but the intended behaviour is plain (ignore the unknown mode only). CONFIRMED-NARROW, related to an open issue, not identical to it.
- Lean: `wacAllow_unrecognised`; faithful.
- Minimal input: `cases/nwx-14-wac-allow.cjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| wac-allow (npm) | 1.0.0 | keeps unknown mode and unknown group, and also accepts malformed headers |

  Decisive line (`outputs/NWX-14.wac-allow.txt`): `"user=\"read write delete\", public=\"read\"" -> {"user":["read","write","delete"],"public":["read"]}`.
- Impact class: UNIFORM-REPAIR (one parser only; it is lenient, so it neither discards the header nor drops the unknown mode).

### NWX-15: N3 Patch "MUST NOT contain blank nodes" versus "newly created blank node"
- Source observation: `solid-wac` Obs 7.
- Status: Solid Protocol, Draft Community Group Report 12 May 2024 (current /TR/protocol is the same report); the rule is normative.
- Spec text (protocol.txt): "The ?insertions and ?deletions formulae MUST NOT contain blank nodes." and step 7: "The triples resulting from ?insertions are to be added to the RDF dataset, with each blank node from ?insertions resulting in a newly created blank node."
- Review: Under the constraint, step 7 never applies to syntactic blank nodes. Fixed in the editor's draft: solid/specification pull request 711 "change: allow blank nodes to be inserted in N3 Patches", opened 5 Feb 2025, merged 11 Apr 2025 (https://github.com/solid/specification/pull/711); the participants called the ban a likely mistake. Not yet in a published report. Verdict KNOWN (fixed in the editor's draft, April 2025).
- Lean: `S4` rejects with 422; `freshenBnodes` implements step 7.
- Minimal inputs: `cases/nwx-15-n3patch-bnode.n3`, `nwx-15-n3patch-plain.n3`, `nwx-15-n3patch-bound-bnode.n3`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Community Solid Server (file.json, WAC) | 7.3.1 | blank node in solid:inserts: 422 "An N3 Patch delete/insert formula can not contain blank nodes."; a variable bound to an existing blank node of the target is reused, not renamed |

  Decisive lines (`outputs/NWX-15.css.txt`): `HTTP/1.1 422 Unprocessable Entity` and the message above.
- Impact class: FOLLOWS-TEXT (the server enforces the 2024 constraint that the editor's draft has dropped).

### NWX-16: root ACL must keep Control, but PUT/PATCH on auxiliary resources must update it
- Source observation: `solid-wac` Obs 10.
- Status: WAC (12 May 2024) and Solid Protocol (12 May 2024); both normative, unchanged at the current URLs.
- Spec text (wac.txt): "The ACL resource of the root container MUST include an Authorization allowing the acl:Control access privilege (acl:Control access mode)." (protocol.txt): "When a PUT or PATCH request targets an auxiliary resource, the server MUST create or update it."
- Review: A PUT that removes every Control authorization from the root ACL cannot satisfy both. A specific rule (the root ACL invariant) plus a general one (auxiliary updates) is a normal reading with a clear winner, so the defect is a missing statement, not a contradiction. Verdict CONFIRMED-NARROW.
- Lean: `srv_root_acl_keep` refuses with 409; the choice is a modelling decision.
- Prior knowledge: web search found nothing on this exact case. (Related, not the same: solid/specification pull request 248 on ACL access.)
- Minimal inputs: `cases/nwx-16-root.acl.ttl` (initial root ACL), `cases/nwx-16-root-acl-nocontrol.ttl`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Community Solid Server (file.json, WAC) | 7.3.1 | PUT of a root ACL with only Read and Write: 205 Reset Content; afterwards GET and PUT on the root ACL both answer 401 |

  Decisive lines (`outputs/NWX-16.css.txt`): `HTTP/1.1 205 Reset Content` then `HTTP/1.1 401 Unauthorized`.
- Impact class: FOLLOWS-TEXT (the server applies the generic update rule and breaks the WAC rule; a client can lock itself out). One server only.

### NWX-17: TREE relation semantics: each value or some value
- Source observation: `tree-ldes` Obs 1.
- Status: TREE hypermedia specification, Draft Community Group Report 20 June 2025 (https://treecg.github.io/specification/ still shows that date). Relation semantics are normative.
- Spec text (tree.txt, section 6): "Thus, for every member materialized at the resource identified by the IRI of a tree:Node, each term of the member specified by tree:path (point 1) MUST satisfy the comparison defined by the rdf:type of the relation (point 2) and the reference value given in tree:value (point 3)." and "When multiple results from the path are found, they need to be interpreted as a logical OR: at least one of these values will fulfill the comparator."
- Review: For a member with path values 5 and 9 and a GreaterThanRelation 7, the first sentence says the relation does not hold (5 fails), the second says it holds. Pruning decisions differ (a node can be pruned on one reading and not on the other). Both sentences are normative and in the same section. Verdict CONFIRMED-NORMATIVE.
- Lean: `HoldsEach`, `HoldsSome`, `readings_differ`, `prune_sound_each`, `prune_sound_some`; faithful.
- Prior knowledge: no report found; related text was introduced with TREEcg/specification issue 116 (open) on defining relations through SPARQL algebra.
- Implementations: not tested. ldes-client 0.6.2 evaluates only ordering relations (Equal, LessThan, GreaterThan, InBetween) on its configured timestamp path (`outputs/NWX-17.grep.txt`); `@comunica/actor-extract-links-tree` 0.8.0 extracts links only and does no relation evaluation. No installed tool prunes on a general multi-valued tree:path.
- Impact class: NOT-TESTED.

### NWX-18: SubstringRelation "conform to the SUBSTR SPARQL function"
- Source observation: `tree-ldes` Obs 5.
- Status: TREE draft, section 8.1.3 (normative).
- Spec text (tree.txt, 8.1.3): "tree:SubstringRelation — All elements in the related node have this substring. MUST conform to the SUBSTR SPARQL function."
- Review: SPARQL SUBSTR(str, start, length) extracts by position; the test the sentence describes is CONTAINS. The saved vocabulary file says "All members of this related node contain this substring", so the intended meaning is clear. Verdict CONFIRMED-NARROW.
- Lean: translated as CONTAINS.
- Prior knowledge: the sentence is quoted in TREEcg/specification issue 116 (open, https://github.com/TREEcg/specification/issues/116), which proposes the SPARQL-algebra wording; no report of the SUBSTR mismatch found.
- Implementations: ldes-client 0.6.2 has no Substring case (`outputs/NWX-18.grep.txt`); comunica extract-links 0.8.0 none.
- Impact class: NOT-TESTED.

### NWX-19: overview page matches neither initialization pattern
- Source observation: `tree-ldes` Obs 11.
- Status: LDES 1.0.0 (9 May 2026, https://semiceu.github.io/LinkedDataEventStreams/releases/1.0.0/index.html); section 3 and 3.1 normative; text unchanged.
- Spec text (ldes.txt, 3): "I can denote the event stream itself, the root node, a redirect to the root node, or an overview page with exactly one tree:view property in the page." and (3.1) "the client MUST look for the patterns ?s tree:view <> with <> the base IRI (after redirect)" and "it MUST look for the pattern I tree:view ?o instead".
- Review: An overview page whose only tree:view triple has subject S different from I and object different from the page matches neither pattern, so the algorithm ends in the error branch although I is declared valid. Other overview-page shapes do match (for example when the view object is the page, or when the subject is I). The gap is real but the intended reading (follow the single tree:view) is clear. CONFIRMED-NARROW.
- Lean: `init_overview`; translated as written.
- Prior knowledge: no report found.
- Minimal input: `cases/nwx-19-ldes-server.mjs` (routes /overview, /stream, /root).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| ldes-client (CLI, node v22.24.0) | 0.6.2 | I = overview page: error "No applicable tree:view found"; control I = stream IRI: member emitted |

  Decisive line (`outputs/NWX-19.ldes-client.txt`): `Error: No applicable tree:view found`.
- Impact class: FOLLOWS-TEXT (one client, which implements the two patterns exactly).

### NWX-20: independent aspects versus profile outranks other dimensions
- Source observation: `conneg-profile` Obs 2.
- Status: W3C Working Draft 20 November 2026 (https://www.w3.org/TR/dx-prof-conneg/ same date); 7.1 is in the Abstract Model, 8.2 in the HTTP functional profile.
- Spec text (dx-prof-conneg.txt, 7.1): "These aspects are to be treated independently so content negotiation for a resource involving negotiation by profile and negotiation by any other aspects will not affect each other." (8.2): "a representation that conforms to a listed profile, but has a low preference score on other dimensions, SHOULD be considered as more desired than a representation with a higher preference score on other dimensions but that does not conform to any listed profile."
- Review: Under 8.2 the chosen media type depends on the Accept-Profile preference, so the dimensions do affect each other. 8.2 is a SHOULD in a functional profile, 7.1 abstract prose; "independently" can be read as separate scoring axes with the profile axis ranked first. Weak conflict. CONFIRMED-NARROW.
- Lean: `dims_not_independent`, `IndependentDimensions`; faithful as a statement of the tension.
- Prior knowledge: none found.
- Impact class: NOT-TESTED (no installable implementation tried).

### NWX-21: QSA profile "a profile of" QSA Alternate Keywords while the latter adds a MUST
- Source observation: `conneg-profile` Obs 3.
- Status: same Working Draft; 8.3.1.2 normative, appendix A.2 explanatory with the ontology.
- Spec text (dx-prof-conneg.txt, 8.3.1.2): "The two profiles are the "QSA Functional Profile" and "QSA Alternate Keywords Functional Profile" with the former being a profile of the latter." and "servers conforming to this functional profile additionally MUST present a mechanism to allow clients to discover what value is used". A.2: "anything that is conformant with the QSA Functional Profile profile would necessarily by conformant with the QSA Alternate Keywords Functional Profile profile".
- Review: A server meeting every requirement of the QSA profile but offering no key-discovery mechanism fails the Alternate Keywords profile, so the stated inclusion is false as a conformance claim; with a discovery mechanism added (fixed key `_profile` announced) it holds. The claim feeds only the profile description (prof:isProfileOf). Verdict CONFIRMED-NARROW.
- Lean: `qsa_not_qsaAlt'`, `qsa_to_qsaAlt`.
- Prior knowledge: none found.
- Impact class: NOT-TESTED.

### NWX-22: conneg/altr versus connegp/altr
- Source observation: `conneg-profile` Obs 11.
- Spec text (dx-prof-conneg.txt, 8.3.4): "the Alternate Profiles Data Model identified by the URI http://www.w3.org/ns/dx/conneg/altr". Everywhere else (Example 20, the ontology): `http://www.w3.org/ns/dx/connegp/altr`.
- Review: A wrong identifier inside a SHOULD clause, the rest of the document is consistent; present in the current Working Draft too (fetched). CONFIRMED-NARROW. No test beyond dereferencing: neither `http://www.w3.org/ns/dx/conneg/altr` nor `http://www.w3.org/ns/dx/connegp/altr` resolves (both answer 404 after the https redirect, `outputs/NWX-22.curl.txt`).
- Lean: `altrModelUri`.
- Prior knowledge: none found.
- Impact class: NOT-TESTED (no implementation found that emits either URI).

## Tools and versions
- Node v20.19.2 (system) and v22.24.0 (npm package `node@22`, needed by ldes-client).
- @solid/access-control-policy 1.0.0, wac-allow 1.0.0, @solid/community-server 7.3.1, ldes-client 0.6.2, jsonld 9.0.0 (reused from the earlier jsonld round), activitypub-express 4.4.2 (source only), @comunica/actor-extract-links-tree 0.8.0 (source only), Rust acp crate 0.1.0 (source on docs.rs, read only).
- Installs under `$DATA/semweb-audit-scratch/newdefects/new-web/` (about 460 MB). Commands in `semweb_ext/newdefects/new-web/COMMANDS.md`.

## Not done
- No LD Patch, LWS, WebSub hub/subscriber, or Conneg-by-Profile implementation was run; none found installable in the time allowed.
- ActivityPub servers (Mastodon and similar) not run; only one library's source read.
- The GitHub issue trackers (w3c/websub, w3c/activitystreams, solid/*, TREEcg/*, w3c/lws-protocol) could not be searched with the API: the shared rate limit was exhausted. Searches used the web search tool and individual page fetches; absence of an issue is therefore weakly supported.
- The ACP check covers two engines only (Community Solid Server's own ACP support was not exercised).
