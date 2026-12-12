# ActivityPub: Lean translation coverage

## Documents

- ActivityPub, W3C Recommendation 23 January 2018, https://www.w3.org/TR/activitypub/ (dated URL https://www.w3.org/TR/2018/REC-activitypub-20180123/), downloaded 11 December 2026.
- ActivityPub errata, https://www.w3.org/wiki/ActivityPub_errata (linked from the Recommendation; page last edited 16 February 2026), 14 entries, each translated or listed below.
- Activity Streams 2.0 and the Activity Vocabulary are used only through the small fragment ActivityPub needs, defined in `Owl2Verify/SemWeb/Full/ActivityPub/Base.lean`; the ActivityStreams module is not imported. No definitions were copied from other modules.

## Summary

- Normative items: 189 (175 from the Recommendation, 14 errata entries).
- full: 137; simplified: 19; parameter: 9; omitted: 24.
- Lean: 12 files, 4,343 lines (`Owl2Verify/SemWeb/Full/ActivityPub.lean` and `Owl2Verify/SemWeb/Full/ActivityPub/*.lean`).
- 153 theorems and 55 `example` checks; no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`.
- Main results: `ref_serverConforms`, `ref_serverShould`, `ref_federatedConforms` (the reference server meets every translated client-to-server and server-to-server clause, for every environment satisfying `Env.WF`); `witness_conforms` instantiates them with a concrete well-formed environment; `acceptLiteral_fails` shows the printed second paragraph of 7.5 cannot be met.
- Three most important limits:
  1. JSON-LD is not processed: documents are compacted JSON compared member by member, so `@context`-dependent meaning (other prefixes, expanded forms) is outside the model; only the three spellings of Public are recognised.
  2. Uniqueness of new identifiers (3.1, 6) is proved under an invariant (`FreshIds`: no minted id is used yet) whose preservation by `step` is not proved; time, retries, caching, paging, rate limits and HTML sanitising are not modelled.
  3. Authentication, signatures, content negotiation and URI syntax are parameters; origin validation (section 3, B.2) compares only type, author and content, and the B.3 / B.4 fetch guard is defined but not wired into the reference server's fetches.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, 1, 1.1 | Overview, the two layers, the walk-through prose | - | omitted | Non-normative; its Examples 1-6 are translated (next row). |
| 1 | Examples 1-6 (Alyssa and Ben) | `ex1`, `ex2`-`ex6`, `ex4Note`, `ex5Body`, `ex6Note`, checks in `Examples` and `Network` | full | See Validation. |
| 2 | Non-normative parts; RFC 2119 keywords | - | omitted | Editorial; each keyword is translated where it occurs. |
| 2.1 | Three conformance classes: Client, Server, Federated Server | `ClientConforms`, `ServerConforms` (+ `ServerShould`), `FederatedConforms`; `ref_serverConforms`, `ref_serverShould`, `ref_federatedConforms` | full | Each class is the conjunction of the translated clauses of its part. |
| 2.1 | "servers may still implement one without the other" | `Config.c2s`, `Config.s2s` | full | |
| 3 | Objects; Activity Vocabulary core classes | `Json`, `activityTypes`, `actorTypes`, `collectionTypes`, `Json.types`, `Json.refs` | simplified | Only the part of AS 2.0 ActivityPub needs, defined locally; the ActivityStreams module is not imported. |
| 3 | SHOULD include the ActivityPub context; MAY add more | `hasAsContext` | full | Checked on Examples 1, 3, 9 (`Misc`). |
| 3 | "the same URI / IRI conventions as in ActivityStreams" | `IRI`, `Env.isValidUri`, `Env.origin` | parameter | URI syntax and origin delegated. |
| 3 | SHOULD validate received content (spoofing); Example 7 | `originConfirms`, `originConfirmsAct`, `InCtx.hVerified`, `inCreate` | simplified | "appears as received at its origin" is compared on type, `attributedTo`, `content` only; signatures not modelled. |
| 3.1 | MUST unique global identifiers unless transient | `Env.WF.mint_inj`, `FreshIds`, `S6_NewIdLocation` | simplified | Uniqueness of server-minted ids; freshness proved under the invariant `FreshIds`, whose preservation is not proved. |
| 3.1 | Identifier groups: dereferenceable URI of the originating server's authority, or JSON `null` | `IdFromOrigin`, `IdentifierOk` | full | Errata variant `IdentifierOkErrata`. |
| 3.1 | Publicly facing content SHOULD use HTTPS | `PublicUsesHttps` | full | Predicate; not imposed on the reference server. |
| 3.1 | Identifiers MUST be provided in server-to-server activities unless transient | `S3_1_DeliveredHaveIds`, `ref_deliveredHaveIds` | full | Outbox deliveries; forwarded activities and Accept/Reject answers carry ids by construction. |
| 3.1 | C2S: SHOULD allocate an id "in the actor's namespace" | `outboxActivity`, `Env.mint`, `Env.WF.mint_origin` | simplified | "Namespace" read as this server's origin (Observation 10). |
| 3.1 | All objects have `id` (MAY be omitted if transient) and `type` | `HasIdAndType`, `OutCtx.hTyped` | full | |
| 3.2 | GET dereferences an object's id | `getResource` | full | |
| 3.2 | MAY use content negotiation | `Env.acceptAllows`, `acceptOk` | parameter | RFC 7231 negotiation delegated. |
| 3.2 | MUST present the AS representation for `application/ld+json; profile=...` | `S3_2_PresentsAS`, `ref_presentsAS` | full | For objects the requester may see (Observation 14). |
| 3.2 | SHOULD also for `application/activity+json` | `S3_2_PresentsActJson`, `ref_presentsActJson` | full | |
| 3.2 | Client MUST send the Accept header | `ClientGetOk` | full | |
| 3.2 | MAY other behaviour for requests that do not comply | `getResource` (406) | full | |
| 3.2 | MAY require authorization; own rules | `Env.authUser`, `visibleTo` | parameter | Authentication delegated; `visibleTo` is the reference rule. |
| 3.2 | SHOULD fail with the appropriate code or 403; MAY 404 | `S3_2_FailsUnauthorized`, `ref_failsUnauthorized`, `Config.hideExistence` | full | |
| 3.3 | `source`: an object with `content` and `mediaType`; Example 8 | `sourceOk` | full | |
| 3.3 | Note: clients that cannot handle a mediaType | - | omitted | Non-normative UI advice. |
| 4 | Actors: AS actor types or others; retrieved like objects | `actorTypes`, `visibleTo` | full | |
| 4 | ID normalisation (three steps) | `normalizeId` | full | Example in `Examples`. |
| 4 | "Once the actor's URI has been identified, it should be dereferenced" | `Env.fetch` | parameter | |
| 4 | Note: users and actors | - | omitted | Informative. |
| 4.1 | Actors MUST have `inbox` and `outbox` | `actorMust` | full | |
| 4.1 | SHOULD `following`, `followers` | `actorShould` | full | |
| 4.1 | MAY `liked`; Example 9 | `ex9` checks | full | |
| 4.1 | MAY `streams`, `preferredUsername` | (any member allowed) | full | No constraint. |
| 4.1 | `endpoints`: nested mapping or link | `Endpoints`, `endpointsOf` | full | |
| 4.1 | `proxyUrl`: POST of an urlencoded `id` | `Endpoints.proxyUrl`, `proxyRequest` | simplified | Form encoding not modelled (body kept as the decoded member). |
| 4.1 | `oauthAuthorizationEndpoint`, `oauthTokenEndpoint` | `Endpoints` fields | parameter | OAuth delegated. |
| 4.1 | `provideClientKey`, `signClientKey` | `Endpoints` fields | parameter | Linked Data / HTTP Signatures delegated. |
| 4.1 | `sharedInbox` endpoint | `Endpoints.sharedInbox`, `Recip.shared`, `Kind.sharedInbox` | full | |
| 4.1 | sharedInbox SHOULD be a publicly readable OrderedCollection of Public objects | `StateWF`, `presentItems` | full | |
| 4.1 | Reading the sharedInbox MUST NOT present non-Public objects | `S4_1_SharedInboxPublic`, `ref_sharedInboxPublic` | full | |
| 4.1 | Notes: `url`, `name`, `summary`, `icon`; natural language | - | omitted | Informative (errata adjusts the note). |
| 5 | AS collections; paging | `Coll`, `Coll.render`, `collMembers` | simplified | Paging not modelled: one page with all items. |
| 5 | OrderedCollection MUST be presented in reverse chronological order | `S5_ReverseChronological`, `reverseChronological_any` | full | Insertion order (the Note leaves the property open); holds for any handler on the state type. |
| 5.1 | Outbox discovered through the actor's `outbox` | `Server.actorColl`, `ClientPostOk` | full | |
| 5.1 | Outbox MUST be an OrderedCollection | `StateWF`, `render_ordered` | full | |
| 5.1 | Contents filtered by the reader's permissions | `presentItems` (outbox) | full | |
| 5.1 | Without Authorization: all Public posts (should) | `S5_1_OutboxPublic`, `ref_outboxPublic` | full | |
| 5.1 | Number of items at the server's discretion; accepts POST | `handle` | full | No constraint. |
| 5.2 | Inbox discovered through `inbox`; MUST be an OrderedCollection | `StateWF`, `render_ordered` | full | |
| 5.2 | Contains all received activities; SHOULD filter by permission | `localTargets`, `presentItems` (inbox) | full | |
| 5.2 | MUST de-duplicate by id | `S5_2_InboxDedup`, `ref_inboxDedup`, `Coll.push` | full | Both at insertion and at presentation. |
| 5.2 | Federated inboxes accept POST | `postInbox` | full | |
| 5.2 | Non-federated servers SHOULD answer 405 | `S5_2_NonFederated405`, `ref_nonFederated405` | full | |
| 5.3 | Every actor SHOULD have `followers`; filled as a side effect of Follow | `inFollow` | full | Added on Accept only (errata reading, Observation 2). |
| 5.3 | MUST be Collection or OrderedCollection; MAY be filtered | `render_type` | full | |
| 5.3 | Note: default delivery target | - | omitted | Advice. |
| 5.4 | Every actor SHOULD have `following`; side effect | `inAccept` | full | |
| 5.4 | MUST be Collection or OrderedCollection; MAY be filtered | `render_type` | full | |
| 5.5 | `liked` MAY; objects of the actor's Likes | `effLike`, `S6_8_Liked` | full | |
| 5.5 | MUST be Collection or OrderedCollection; MAY be filtered | `render_type` | full | |
| 5.6 | Public collection identifier; Example 10 | `asPublic`, `ex10` | full | |
| 5.6 | Accessible to all users without authentication | `public_visible` | full | |
| 5.6 | MUST NOT deliver to the Public collection | `resolveTarget`, `recipients_ok` | full | |
| 5.6 | MAY use sharedInbox for public posts | `Config.publicToAllShared` | full | |
| 5.6 | Note: `Public` and `as:Public` also accepted | `isPublicId` | full | |
| 5.7 | `likes` MAY; Like activities added as side effect | `inCount` | full | |
| 5.7 | MUST be Collection or OrderedCollection | `render_type` | full | |
| 5.7 | Note: liked vs likes | - | omitted | Informative (errata corrects it). |
| 5.8 | `shares` MAY; Announce side effect; MUST be Collection or OrderedCollection | `inCount`, `render_type` | full | |
| 6 | Client MUST discover the outbox and POST with the AS Content-Type | `ClientPostOk` | full | |
| 6 | Servers MAY treat `application/activity+json` as equivalent (C2S) | `Config.actJsonC2S`, `ctOk` | full | |
| 6 | MUST be authenticated as the outbox owner | `S6_Authenticated`, `ref_authenticated` | full | |
| 6 | Body: one Activity, or one non-Activity object to be wrapped | `outboxActivity`, `OutCtx` | full | |
| 6 | Example 11 | `ex11`, `ex11Body` | full | |
| 6 | MUST ignore a submitted id and generate a new one | `outboxActivity_id`, `S6_NewIdLocation`, `ref_newIdLocation` | simplified | "New" proved under the invariant `FreshIds` (Observation 4 on objects). |
| 6 | MUST return 201; Location unless transient; Example 12 | `S6_CreatedOrError`, `S6_NewIdLocation`, Example 12 check | full | |
| 6 | MUST remove `bto` / `bcc` before delivery | `S6_StripBlind`, `ref_stripBlind` | full | |
| 6 | MUST use the original `bto` / `bcc` to determine recipients | `deliverEdits` on the unstripped activity, `recipients_complete` | full | |
| 6 | MUST add the activity to the outbox | `S6_NewIdLocation` (push), `outboxSuccess` | full | |
| 6 | Further side effects per type; no timing guarantee | `outEffects` | full | |
| 6 | Servers without C2S SHOULD answer 405 | `S6_NoC2S405`, `ref_noC2S405` | full | |
| 6 | HTTP caching SHOULD be respected | - | omitted | Caching not modelled. |
| 6.1 | Server forwards only to `to`, `bto`, `cc`, `bcc`, `audience` | `audienceProps`, `recipients` | full | |
| 6.1 | Followers / Public are good default addressing | - | omitted | Advice. |
| 6.1 | Clients SHOULD add authors of attached objects (MAY their addressing); Examples 13-14 | `suggestedAddressees`, `ClientAddressesAttached` | full | |
| 6.1 | Clients MAY recurse, SHOULD limit | `suggestedAddressees` | simplified | One level only. |
| 6.1 | MAY let the user amend addressing | - | omitted | UI. |
| 6.1 | MUST provide `object` (nine types) and `target` (Add, Remove) | `needsObject`, `needsTarget`, `hasRequiredProps`, `S6_1_RequiredProps` | full | |
| 6.2 | Create: the embedded object is created | `effCreate` | full | |
| 6.2 | SHOULD copy the actor to `attributedTo` | `prepCreate` | full | Checked on Examples 2/3 and 15/16; no general theorem. |
| 6.2 | SHOULD copy recipients both ways | `mergeAud`, `mergeAud_sup` | full | |
| 6.2.1 | MUST accept a non-Activity object, wrap it, give ids to both | `S6_2_1_Wrap`, `ref_wrap` | full | |
| 6.2.1 | Note: Location should be the Create's | Example 15 check | full | |
| 6.2.1 | MUST copy `to`/`bto`/`cc`/`bcc`/`audience` to the Create; Examples 15-16 | `ref_wrap`, `ex16` check | full | Example 16 also copies `published` (Observation 7). |
| 6.3 | Update MUST modify the object, given permission | `effUpdate`, `canModify`, `permOk`, `S6_3_Update`, `ref_update` | full | |
| 6.3.1 | Partial update of top-level members; `null` removes | `partialUpdate` | full | Errata variant `partialUpdateErrata`. |
| 6.3.1 | S2S and server-to-client updates carry the whole new object | `deliveredForm` | full | |
| 6.4 | Delete: MAY replace by a Tombstone | `effDelete`, `tombstoneOf` | simplified | Timestamps not kept. |
| 6.4 | SHOULD answer 410 with the Tombstone, else 404; Example 17 | `ref_tombstone410`, `ref_deleted404`, Example 17 check | full | |
| 6.5 | Follow: add to `following` when and only if an Accept arrives | `S6_5_FollowWaits`, `ref_followWaits`, `inAccept` | full | |
| 6.6 | Add: SHOULD add to target unless not owned / not allowed | `effAdd`, `Config.allowAdd` | full | |
| 6.7 | Remove: same exceptions | `effRemove`, `Config.allowRemove` | full | |
| 6.8 | Like: SHOULD add the object to `liked` | `S6_8_Liked`, `ref_liked` | full | |
| 6.9 | Block: SHOULD prevent the blocked actor from interacting | `effBlock`, `S6_9_BlockEnforced`, `ref_blockEnforced` | simplified | Read as: the blocker's inbox drops the blocked actor's activities (Observation 12). |
| 6.9 | SHOULD NOT deliver Block to its object | `blockExclude`, `recipients_mem` | full | |
| 6.10 | Undo and undone activity MUST have the same actor | `S6_10_UndoSameActor`, `ref_undoSameActor` | full | |
| 6.10 | Side effects should be undone (Like, Follow, Block) | `effUndoOut` | simplified | Collections and blocks only; no counters. |
| 6.10 | Create / Add are undone by Delete / Remove instead | `effUndoOut` (no effect) | full | |
| 6.11 | Federated servers MUST deliver every outbox activity | `outboxSuccess` deliveries | full | Errata: SHOULD, MAY filter (row below). |
| 6.12 | Uploading media | - | omitted | Non-normative. |
| 7 | An activity sent SHOULD have an id unless transient | `ref_deliveredHaveIds` | full | |
| 7 | POST MUST use the AS Content-Type; GET the Accept header | `S7_DeliveryContentType`, `ref_deliveryContentType`, `ClientGetOk` | full | |
| 7 | SHOULD treat `application/activity+json` as equivalent (S2S) | `inboxCheck` (`ctOk E true`) | full | |
| 7 | Recipients found by following links until an actor | `resolveTarget` | full | |
| 7 | What usually triggers delivery | `outboxSuccess`, forwarding in `inboxSuccess` | full | |
| 7 | MUST provide `object` / `target` in S2S deliveries | `InCtx.hReq` (receiver refuses otherwise), `OutCtx.hReq` | simplified | Not proved separately for the sending side's delivered body. |
| 7 | HTTP caching SHOULD be respected | - | omitted | Caching not modelled. |
| 7.1 | Applies to federated servers only | `Config.s2s` | full | |
| 7.1 | Targets from `to`/`bto`/`cc`/`bcc`/`audience`; inbox from the actor document | `recipients`, `resolveTarget`, `deref` | full | |
| 7.1 | Collections MUST be dereferenced with the user's credentials | `resolveTarget` (`deref ... (some as)`) | full | |
| 7.1 | MUST limit layers of indirection (MAY be one) | `Config.depth`, `resolveTarget_zero_collection` | full | |
| 7.1 | MUST de-duplicate the final recipient list | `recipients_ok`, `dedupStr` in `deliveryInboxes` | full | |
| 7.1 | MUST exclude the activity's own actor | `recipients_ok` | full | |
| 7.1 | Note: no recipients means private; Public only means no delivery | `unaddressed_private`, `resolveTarget` | full | |
| 7.1 | POST with the user's authorization, activity as body; receiver adds it to the inbox | `deliveryRequest`, `Env.credentials`, `localTargets` | full | |
| 7.1 | Delivery to a non-federated server SHOULD get 405 | `ref_nonFederated405` | full | |
| 7.1 | SHOULD deliver asynchronously and retry on network errors | `Server.sent` (queued requests) | simplified | No retries; network errors not modelled. |
| 7.1 | Same-origin delivery may use any internal mechanism | `pushInbox` in `deliverEdits` | full | |
| 7.1 | Note: relationship to LDN | - | omitted | Informative. |
| 7.1.1 | MUST target and deliver to the audience fields (individuals or collections owned by the actor) | `deliverEdits ... audienceProps` | full | Reading of "owned by the actor" (Observation 9). |
| 7.1.2 | Note: ghost replies | `gA0`, `benReply` example | full | |
| 7.1.2 | MUST forward to `to`/`cc`/`audience` iff the three conditions | `shouldForward`, `ForwardConditions`, `shouldForward_iff` | full | |
| 7.1.2 | SHOULD recurse through linked objects, SHOULD limit | `ownsLinked`, `linkedObjects`, `Config.forwardDepth` | full | |
| 7.1.2 | MUST only target the original activity's addressing | `inboxSuccess` (`forwardProps` of the received activity) | full | |
| 7.1.2 | MAY filter delivery targets | `Config.keepTarget` | full | |
| 7.1.3 | MAY deliver to followers through a shared `sharedInbox` | `deliveryInboxes`, `Config.sharedInboxes` | full | |
| 7.1.3 | MAY deliver Public objects to all known sharedInboxes | `Config.publicToAllShared`, `Config.knownShared` | full | |
| 7.1.3 | MUST still deliver to recipients without a sharedInbox | `S7_1_3_StillDeliver`, `stillDeliver` | full | |
| 7.1.3 | The receiving server takes part in targeting | `localTargets` (sharedInbox case) | simplified | Direct addressees and local followers of the sender only. |
| 7.2 | Create in an inbox: appears in the inbox; likely stored | `localTargets`, `inCreate` | full | |
| 7.3 | Update SHOULD replace the copy completely | `inUpdate` | full | |
| 7.3 | MUST make sure the Update is authorized (same origin) | `S7_3_UpdateAuthorized`, `ref_updateAuthorized` | full | Observation 13 on activities without id. |
| 7.4 | Delete SHOULD remove (if owned by the sender); MAY Tombstone | `inDelete`, `S7_4_DeleteOwned`, `ref_deleteOwned` | full | |
| 7.4 | Remark: remote deletion cannot be enforced | - | omitted | No formal content. |
| 7.5 | Follow SHOULD be answered by Accept or Reject delivered to the follower | `inFollow`, `mkAnswer`, Network round trip | full | |
| 7.5 | MAY answer automatically or later; MAY omit the Reject | `Config.answerFollow`, `Config.sendReject` | full | |
| 7.5 | Accept received: SHOULD add the actor to the object actor's followers (as printed) | `S7_5_AcceptLiteral`, `acceptLiteral_fails` | full | Translated literally and shown unsatisfiable (Observation 1). |
| 7.5 | Reject: MUST NOT add the actor to the followers | `S7_5_RejectNoFollower`, `ref_rejectNoFollower` | full | |
| 7.5 | Note: unreachable followers | - | omitted | Advice. |
| 7.6 | Accept: effect depends on the object's type | `inAccept` | full | Only Follow has an effect. |
| 7.6 | Accept of a Follow sent by the receiver: SHOULD add the actor to `following` | `inAccept`, Network round trip | full | |
| 7.7 | Reject: MUST NOT add to `following` | `S7_7_RejectNoFollowing`, `ref_rejectNoFollowing` | full | |
| 7.8 | Add in an inbox | `effAdd` | full | |
| 7.9 | Remove in an inbox | `effRemove` | full | |
| 7.10 | Like: SHOULD add to `likes` if present | `inCount` | full | |
| 7.11 | Announce: SHOULD add to `shares` if present | `inCount` | full | |
| 7.12 | Undo: same scope and restrictions as 6.10 | `inUndo`, `S7_12_UndoSameActor`, `ref_undoSameActorIn` | full | |
| A | Internationalisation | - | omitted | Non-normative. |
| B.1 | Authentication and authorization mechanisms | `Env.authUser`, `Env.credentials` | parameter | |
| B.2 | Verify content and that the actor really posts it | `OutCtx.hActor`, `InCtx.hVerified` | simplified | Same check as section 3. |
| B.3 | Localhost requests off by default | `mayFetch`, `Config.allowLocalhost`, `Env.isLocalhost` | simplified | The guard is defined and checked on examples; the reference's `Env.fetch` calls are not routed through it. |
| B.4 | Whitelist safe URI schemes | `mayFetch`, `Config.safeSchemes`, `Env.scheme` | simplified | As B.3. |
| B.5 | Limit recursion when resolving objects | `Config.depth`, `Config.forwardDepth` (fuel of `resolveTarget`, `ownsLinked`) | full | |
| B.6 | Spam filtering | `Config.keepTarget` | parameter | |
| B.7 | Federation denial of service; rate limits; exponential backoff | - | omitted | Time and load not modelled. |
| B.8 | Client-to-server rate limiting | - | omitted | Time and load not modelled. |
| B.9 | Limit the size of collection pages | - | omitted | Paging not modelled. |
| B.10 | Sanitise markup | - | omitted | HTML not modelled. |
| B.11 | Omit `bto` / `bcc` when displaying | `presentObj`, `display_omits_blind` | full | |
| C, D | Acknowledgements, references | - | omitted | No formal content. |
| refs | Activity Streams 2.0 and Activity Vocabulary | `Base` | simplified | The needed fragment only. |
| refs | JSON-LD 1.0 | `Json` | simplified | Compacted documents handled as plain JSON; no expansion or context processing. |
| refs | RFC 7231: methods, status codes, headers, media types, negotiation | `Method`, `Request`, `Response`, `header?`, `Env.isLdAs`, `Env.isActJson`, `Env.acceptAllows` | parameter | Headers as data; grammars delegated. |
| refs | RFC 7234 caching | - | omitted | |
| refs | Linked Data Notifications | - | omitted | Informative overlap only. |
| Errata | 6.11: "SHOULD perform delivery ... MAY filter" | `S7_1_1_DeliveryErrata`, `recipients_errata`, `Config.keepTarget` | full | |
| Errata | 7.1.1: "SHOULD target and deliver ... MAY filter" | `S7_1_1_DeliveryErrata`, `recipients_errata` | full | |
| Errata | 5: ordering applies to these OrderedCollections only | `S5_ReverseChronological` | full | Extension collections not modelled. |
| Errata | 4.1 note on natural-language properties | - | omitted | Note. |
| Errata | 5.7 note: `liked` holds objects | `effLike` | full | |
| Errata | 4.1: `inbox` defined like `outbox` (an OrderedCollection) | `actorMust`, `StateWF` | full | |
| Errata | 7.5 second paragraph wrong (following, not followers) | `acceptLiteral_fails`, `inAccept` | full | |
| Errata | 5.3: followers are not everyone who sent a Follow | `inFollow`, Reject example `g2` | full | |
| Errata | 3.2 wording ("used to dereference") | `getResource` | full | No formal change. |
| Errata | 3.2 "retrieve the object" | `ClientGetOk` | full | No formal change. |
| Errata | 7.1.2 "original activity" | `inboxSuccess` | full | Already the reading taken. |
| Errata | 3.1 "actor's namespace" removed | `outboxActivity`, `Env.WF.mint_origin` | full | |
| Errata | 3.1 `null` identifiers removed | `IdentifierOkErrata`, `Misc` example | full | |
| Errata | 6.3.1 `null` sentence removed | `partialUpdateErrata`, `Examples` example | full | |

## Validation

All checks are `decide +kernel` (or `rfl`) on concrete data; expected values were taken from the document's text, not from evaluation.

- Example 1 and Example 9: actor has `inbox`/`outbox` (MUST) and `following`/`followers` (SHOULD); Example 9 includes the AS context.
- Examples 2 and 3: posting Example 2 gives 201 with Location equal to Example 3's id; the stored Create equals Example 3 (member order and the object's `@context` ignored); it is delivered to Ben's inbox with the AS Content-Type and lands in Ben's inbox; a second delivery is not listed twice (5.2).
- Example 4: Ben's server produces Example 4 (identifiers 51086 / 51085 as in the document); Alyssa's inbox and store receive it; her authenticated GET of the inbox shows it, an anonymous GET does not.
- Example 5: a Like is not wrapped and equals Example 5; the object goes to `liked`; an Undo removes it (6.10).
- Example 6: equals the document's Create; delivered to Ben (the follower) and not to Public; an anonymous outbox GET shows only this public Create.
- Example 7: the origin check fails without a document at the origin, passes with the same document, fails with a different author.
- Example 8: `source` well formed; a string `source` is not.
- Example 10: Public and its two compact spellings recognised.
- Examples 11 and 12: Example 11 is a conforming client request; the response is 201 with `Location: https://dustycloud.org/likes/345`; the article is in Chris's liked collection; recipients are Amy, Nina, Jess, Evan in that order, one POST per inbox (6.1 prose: "the followers of Chris ... Amy, and Amy's followers and Evan").
- Examples 13 and 14: the client added the Article's author (SHOULD) and its addressing (MAY); Example 14 satisfies `ClientAddressesAttached`.
- Examples 15 and 16: the generated Create equals Example 16 up to member order, `@context` and `published`; Location is the Create's id (6.2.1 note).
- Example 17: after a Delete the GET is 410 with a Tombstone equal to Example 17 up to timestamps; without tombstones 404.
- Section 4 ID normalisation on "example.org/alice/"; 6.3.1 partial update and its errata variant; 405 for a server without C2S, 401 without and 403 with the wrong credential; Add without `target` refused (400).
- Multi-server runs: Follow / Accept round trip (nothing in `following` before the Accept; Ben's followers then contain Alyssa; Alyssa's following then contains Ben); Reject round trip (neither); forwarding of a reply to Alyssa's followers (to Carol, not back to Ben; not forwarded a second time; not with recursion limit 0); Block not delivered to its object and the blocked actor's later activity dropped; sharedInbox reading shows only Public items; shared delivery groups Dan and Eve and still delivers to Fay.
- Non-vacuity: `wEnv_WF`, `wCfg_WF`, `witness_conforms`.
- `#print axioms` on the main theorems (scratch file outside the repository): only `propext`, `Classical.choice`, `Quot.sound`.

## Stated claims not proved

- Preservation of `FreshIds` (minted ids unused) by `step`; `S6_NewIdLocation` assumes it.
- That every delivered body (not only the receiver's check) carries `object` / `target` for the nine types (7).
- 6.2 "SHOULD copy actor into attributedTo": checked on Examples 2/3 and 15/16, no general theorem.
- The section 1 claim that outboxes are "generally readable by anyone" beyond Public items, and the 7.1 note on Public-only addressing, are checked on examples only.
- Indirection (7.1, B.5) is bounded by the fuel parameters; there is no claim that a given depth reaches every intended recipient.

## Observations

1. "In the case of receiving an Accept referencing this Follow as the object, the server SHOULD add the actor to the object actor's Followers Collection." (7.5). The Accept arrives at the follower's server, which does not host the object actor's followers collection; `acceptLiteral_fails` shows a state where the clause cannot be met. Choice: follow 7.6 and the errata (add to `following`). Rating: possible defect in normative text (already recorded in the errata).
2. "This is a list of everyone who has sent a Follow activity for the actor, added as a side effect." (5.3). Contradicts Reject (7.5 MUST NOT add). Choice: add on Accept only. Rating: possible defect in normative text (already in the errata).
3. "Federated servers MUST perform delivery on all Activities posted to the outbox" (6.11) and "the server MUST target and deliver to" (7.1.1), against 6.9 "Servers SHOULD NOT deliver Block Activities to their object". Choice: reference excludes the Block's object; both the MUST and the errata SHOULD/MAY-filter readings are stated. Rating: possible defect in normative text (already in the errata).
4. "If an Activity is submitted with a value in the id property, servers MUST ignore this and generate a new id for the Activity." (6). Silent on ids of embedded objects other than the Create-wrapped object. Choice: replace the activity's id and, for Create, the object's; leave others. Rating: narrow (ambiguity).
5. "POST requests (eg. to the inbox) MUST be made with a Content-Type of ..." (7) with no success status stated for inbox POSTs. Choice: 202. Rating: narrow (ambiguity).
6. "null type; this means that this field should be removed from the server's representation of the object." (6.3.1). JSON-LD compaction drops `null` members. Choice: both readings (`partialUpdate`, `partialUpdateErrata`). Rating: possible defect in normative text (already in the errata).
7. Example 16 gives the Create id "https://example.net/~mallory/87374" and the object id "https://example.com/~mallory/note/72" (different hosts for one server) and copies `published`, which 6.2.1 does not require. Choice: compare modulo `published`. Rating: narrow (example).
8. "The values of to, cc, and/or audience contain a Collection owned by the server." and "forward the activity" (7.1.2), with "object" used where the received activity is meant. Choice: forward the received activity with its own addressing. Rating: narrow (already in the errata).
9. "are individuals or Collections owned by the actor." (7.1.1). Whether a collection owned by someone else (e.g. Amy's followers in Example 11) is targeted is unclear; the 6.1 prose for Example 11 says it is. Choice: target all addressed collections reachable with the user's credentials. Rating: narrow (ambiguity).
10. "allocate an object ID in the actor's namespace and attach it to the posted object." (3.1). "Namespace" undefined. Choice: the server's origin (`Env.WF.mint_origin`). Rating: narrow (already in the errata).
11. Example 11 carries the text "Chris liked 'Minimal ActivityPub update client'" as `name`; Example 14, described as the same Like, has it as `summary`. Choice: keep each as printed. Rating: narrow (example).
12. "The server SHOULD prevent the blocked user from interacting with any object posted by the actor." (6.9). What counts as interacting, and on which server, is open. Choice: the blocker's inbox drops activities from the blocked actor. Rating: narrow (ambiguity).
13. "At minimum, this may be done by ensuring that the Update and its object are of same origin." (7.3). A transient Update has no id to compare. Choice: compare the object's id origin with the Update's id origin, or with its actor's origin when the Update has no id. Rating: narrow (ambiguity).
14. "but MUST present the ActivityStreams object representation in response to application/ld+json; profile=..." (3.2), next to "Servers MAY require authorization". Choice: the MUST applies to requests the server authorises. Rating: narrow (ambiguity).
