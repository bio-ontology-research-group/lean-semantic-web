# Linked Web Storage Protocol 1.0 and the LWS 1.0 Authentication Suites: Lean translation coverage

## Documents

All four documents are **W3C Working Drafts** (Recommendation track, "This is a draft document and may be updated, replaced, or obsoleted"); the versions saved below are the ones translated.

- Linked Web Storage Protocol 1.0, W3C Working Draft 03 December 2026, https://www.w3.org/TR/2026/WD-lws10-core-20261203/ (latest: https://www.w3.org/TR/lws10-core/). Main document. Saved: `$DATA/semweb-audit-scratch/full/lws/src/lws10-core.html` (text copy `lws10-core.txt`).
- LWS 1.0 Authentication Suite: OpenID Connect, W3C Working Draft 03 December 2026, https://www.w3.org/TR/2026/WD-lws10-authn-openid-20261203/. Saved: `.../src/lws10-authn-openid.html` (`.txt`).
- LWS 1.0 Authentication Suite: SAML 2.0, W3C Working Draft 16 November 2026, https://www.w3.org/TR/2026/WD-lws10-authn-saml-20261116/. Saved: `.../src/lws10-authn-saml.html` (`.txt`).
- LWS 1.0 Authentication Suite: Controlled Identifiers (self-issued), W3C Working Draft 16 November 2026, https://www.w3.org/TR/2026/WD-lws10-authn-ssi-cid-20261116/. Saved: `.../src/lws10-authn-ssi-cid.html` (`.txt`).
- Activity Vocabulary (W3C Recommendation 23 May 2017), saved `.../src/as2-vocab.html`, used only for the list of activity types of its Section 3.1 (9.2.2 refers to "Activity Streams 2.0 activity type").
- No errata pages exist for working drafts. There is no earlier fragment module or audit report for LWS, so every observation below is new.
- Lean files: `LeanSemanticWeb/Specs/Lws.lean` (umbrella) and `LeanSemanticWeb/Specs/Lws/{Json,Discovery,Store,Server,Clauses,Notify,Authn,Examples,Examples2}.lean`, namespace `LeanSemanticWeb.Specs.Lws`. No other `LeanSemanticWeb` module is imported: a JSON value model, RDF terms and a small HTTP request/response model are defined locally (the JSON type follows the shape of the one in `WebAnnotation/Base.lean`, re-typed, not imported).

## Summary

- Inventory: 154 items (119 full, 10 simplified, 13 parameter, 2 omitted, 10 informative): 134 for the core protocol (covered first and completely; every section reached) and 20 for the three authentication suites. One row per normative requirement group, term group or example.
- Lean: 3,903 lines in 10 files (umbrella plus `Json`, `Discovery`, `Store`, `Server`, `Clauses`, `Notify`, `Authn`, `Examples`, `Examples2`); 94 theorems, no `example` declarations. Most theorems are `decide` / `decide +kernel` checks of the document's examples; six are general proofs (`moveCapabilityTruthfulB_iff`, `listingOkB_iff`, `strEq_iff`, `strIn_iff`, `statusOf_roundtrip`, `selectMedia_honors_lws`). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`; the checked theorems depend at most on `propext`, `Classical.choice`, `Quot.sound`.
- How the translation is organised: the MUST clauses of Sections 5.1.2, 6, 7, 8 and 10 are decidable predicates over ANY server transition (state before, request, response, state after) in `Clauses` (40 clauses in `serverClauses`); `Server` is one executable reference server; `Examples` / `Examples2` run the document's HTTP examples on it and check every clause on each (`serveOk`). Data models (storage description, container representation, notification, subscription, credentials) are JSON validators.
- The three most important limits, in plain words: (1) the reference server is shown to meet all clauses only on the document's examples (about thirty requests), not proved for every state and request; (2) everything the drafts delegate is a parameter: the LWS OAuth profile (who may do what), HTTP itself, URI syntax, JSON Patch, JSON-LD compaction, the LWS context document (still "TODO"), CID documents, JWT / SAML signatures, OpenID discovery and ID-token validation, and the date comparison for If-Modified-Since (`Policy.notModifiedSince`); storage quotas are not modelled; (3) sizes are character counts, entity tags are numbers, and the RDF reading of container listings (used for the 10.1.1 isomorphism rule) is inferred from the example tabs of 7.1.4, because the draft does not include the context document.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| core 1 | Document conventions (non-normative) | - | informative | Non-normative. |
| core 2 | Introduction: private / restricted / public access by a resource manager | `Visibility`, `Visibility.allows` | full | Read as three kinds of read decision. |
| core 2.1 | served resource, requesting agent | `Res`, `Req.agent` | full | A served resource is a resource of the store; the requesting agent is the authenticated agent of the request. |
| core 2.2 | authentication, authorization, resource manager | `AuthZ`, `Policy.auth`, `Req.agent` | parameter | Decisions are delegated to [LWS10-OAUTH] (Section 4). |
| core 2.3 | Conformance: LWS Server / LWS Client respect the MUSTs of Sections 4 and 8 | `ServerClauses`, `serveOk` | simplified | Server: the clauses of `Clauses` over any transition; client obligations have no formal content beyond the request shapes (`Req`). HTTP/1.1 conformance is a parameter. |
| core 2.4 | Scope diagrams (non-normative) | - | informative | Figure and diagram description only. |
| core 3 | agent | `Agent` | full | A URI. |
| core 3 | auxiliary resource (primary resource, lifetime bound) | `AuxKind`, `AuxResource`, `Policy.linksetOf` | simplified | Linkset resources are derived from their primary resource (lifetime bound by construction); metadata resources are "TBD" in the draft and not modelled further. |
| core 3 | Storage Resource, IRI `lws:StorageResource` | `Res`, `StorageResourceIri` | full | |
| core 3 | container, data resource | `ResKind`, `Res.kind` | full | |
| core 3 | containment | `Res.parent`, `Res.items` | full | |
| core 3 | linkset resource | `linksetJson`, `serveLinkset` | full | RFC 9264 JSON form, one link context. |
| core 3 | metadata resource ("conforms to the conventions described in TBD") | - | informative | The draft defers the definition ("TBD"); no requirement is stated. |
| core 3 | resource, information resource | - | informative | Term definitions; they state no requirement. |
| core 3 | storage, storage description, storage root | `Store`, `storageDescription`, `rootOk` | full | "The storage root is the only Storage Resource that does not have a parent": `rootOk`. |
| core 3 | storage controller | `IsStorageController` | parameter | Over a "controls" relation of the authorization model. |
| core 3 | notification, subscription, subscriber, notification suite | `Event`, `Subscription`, `NotificationSuite` | full | |
| core 3 (at risk) | operations create / read / update / delete | `Operation` | full | |
| core 3 (at risk) | core responses success / not permitted / unknown requester / unknown error; success not defined for create | `LwsResponse`, `responseAllowed`, `create_has_no_success` | simplified | Read/update/delete responses are listed only informally; the admissible set is the model's reading. |
| core 4 | Authentication and authorization by [LWS10-OAUTH]; server / client conform to it; MAY support more | `AuthZ`, `Policy.auth` | parameter | The OAuth profile is an editor's draft outside this task. |
| core 5.1 | storage description resource provides capabilities and services | `storageDescription` | full | |
| core 5.1.1 | specialization of a CID document | `validStorageDescription` (`cidValid`) | parameter | CID 1.0 conformance is a parameter. |
| core 5.1.1 | `id` REQUIRED, canonical URI of the storage | `validStorageDescription` | full | URI syntax is a parameter (`UriSyntax`). |
| core 5.1.1 | `type` REQUIRED, `Storage` or set containing it, case-sensitive | `Json.typeIs`, `type_case_sensitive` | full | |
| core 5.1.1 | `capability` OPTIONAL set; each: `id` OPTIONAL URI, `type` REQUIRED string or set; extra properties allowed | `validCapability` | full | |
| core 5.1.1 | `service` REQUIRED set; each: `id` OPTIONAL URI, `type` REQUIRED, `serviceEndpoint` REQUIRED URI; contains a `StorageRoot` service | `validService`, `serviceHasType` | full | "type equals StorageRoot" read as for `Storage` (Observation 2). |
| core 5.1.1 | Example 1 | `example1`, `example1_conforms` | full | |
| core 5.1.2 | GET / HEAD responses on storage resources carry `Link: <storage>; rel="lws#storage"` | `c5_1_2_storageLink`, `metaLinks` | simplified | Checked on successful responses only (Observation 4). |
| core 5.1.2 | Requests for the storage URI return a storage description in `application/cid` unless negotiation requires otherwise | `c5_1_2_description`, `serve` (first branch) | full | When the storage URI is also the root container, the LWS JSON-LD media type selects the container (Observation 5). |
| core 5.1.3 | Storage allowing up-link changes MUST describe `MoveResource` | `MoveCapabilityTruthful`, `moveCapabilityTruthfulB_iff` | full | |
| core 5.1.3 | Clients MUST NOT assume the up link is modifiable without the capability | `clientMayAssumeMovable` | full | As what a client may assume. |
| core 5.1.3 | `appliesTo` OPTIONAL set of strings; absent = data resources only | `validMoveResource`, `moveAppliesTo`, `move_defaults` | full | Several MoveResource capabilities: the first is used (Observation 3). |
| core 5.1.3 | `preservesIdentifier` OPTIONAL boolean; absent = clients MUST NOT assume preservation and MUST rely on the response | `clientMayAssumePreserved`, `c8_6_newIdentifier` | full | |
| core 5.1.3 | Example 2 | `example2`, `example2_conforms`, `example2_move` | full | |
| core 5.1.4 | MUST contain a StorageRoot service whose endpoint is the root container; other services MAY | `hasStorageRootService`, `discoveredRoot` | full | |
| core 5.1.5 | serializable as `application/cid`; `@context` array starting with the CID and LWS URIs; other representations MAY | `contextOk`, `cidMediaType`, `context_order` | full | |
| core 5.1.5 | Example 3 | `example3`, `example3_conforms` | full | |
| core 6.1 | container model; root container without parent; Container / Data resource classification; storage MAY be a root container | `ResKind`, `rootOk`, `serve` | full | |
| core 6.2 | containment via `rel="up"`; up link on GET/HEAD of non-root resources | `Res.parent`, `c6_2_up`, `metaLinks` | full | |
| core 6.2 | `items` property managed by the server; membership changes only by create, delete, move | `Res.items`, `create`, `delete`, `doMove` | full | Clients cannot write `items` (it is not in the linkset model). |
| core 6.3 | Creation: atomically add to items | `c6_3_creation` | full | |
| core 6.3 | Deletion: atomically remove from parent items; container must be empty unless recursive | `c6_3_deletion`, `c8_5_nonEmpty` | full | |
| core 6.3 | Move: atomically remove from former parent and add to destination | `c6_3_move` | full | |
| core 6.3 | No orphans | `noOrphans` | full | Via up links; equal to reachability by `items` under `itemsAgree`. |
| core 6.3 | No cycles | `noCycles` | full | Fuel = number of resources (completeness of the fuel stated, not proved). |
| core 6.3 | integrity "at all times" | `containmentIntegrity`, `c6_3_integrity` | full | Preservation is a transition clause; checked for the reference server on every example, not proved in general. |
| core 6.4 | URIs independent of position; servers assign URIs and MAY use hints; clients SHOULD NOT assume structure | `Policy.mint`, `uniqueUris` | simplified | Identity generation is a parameter; the client SHOULD has no formal content. |
| core 6.5 | listing MUST include all readable contained resources, MAY include others | `ListingOk`, `listingOkB_iff`, `c6_5_listing`, `listing_filtered` | full | Paginated listings: per page only (the union of pages is not one transition). |
| core 6.5 | read access to the listing does not imply access to members, and vice versa | `Policy.auth` | full | Independent decisions per URI. |
| core 7.1 | container representation in `application/ld+json; profile=lws/v1`; others by negotiation | `lwsJsonLd`, `containerRep`, `readContainer` | full | |
| core 7.1.1 | `id`, `type` = "Container", `totalItems` integer (SHOULD accurate), `items` array (empty if empty; current page when paginated) | `validContainerRep`, `totalItemsAccurate`, `containerRepPage` | full | |
| core 7.1.2 | contained description: `id`, `type` (DataResource / Container or array with one), extra URI types MAY; data resources: `representations` (1+); SHOULD `modified` | `validContainedDescription`, `describe`, `typeJson` | full | Description of a data resource = type names DataResource (Observation 6). |
| core 7.1.3 | representations MUST describe the last create/replace media type; `format` MUST; `size` SHOULD | `reprIncludesLast`, `validReprDescription`, `reprsJson` | simplified | Size = character count of the stored content; sizes of negotiated representations are not known to the model. |
| core 7.1.4 | Example container representation (three tabs) | `example714`, `example714_valid`, `example714nt`, `example714_isomorphic`, `example714_matches_server` | full | The RDF reading follows the term mapping visible in the tabs (the context document is not in the draft). |
| core 8 | four operations; atomic and consistent; failures without partial side effects | `serve`, `c8_atomic` | full | |
| core 8 | SHOULD give enough error detail without leaking | - | omitted | No formal content. Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| core 8 | 507 / 412 mappings, RFC bindings (7231, 7233, 5789, 8288, 9264) | `serve` | informative | The sentence says the binding uses standard status codes, adds mappings "such as" 507 and 412, and "tries to adhere" to the RFCs; it states no requirement. The 412 behaviours are the rows of 8.1.1 and 8.4; the status table is 8.7. |
| core 8.1.1 | metadata model: typed links with target, relation, attributes; representations; up link part of metadata | `Link`, `allLinks` | full | |
| core 8.1.1 | linkset resource for each resource per RFC 9264; discovery by `rel="linkset"`; `application/linkset+json`; server-managed; atomic | `linksetJson`, `metaLinks`, `c8_1_1_linksetRead`, `c8_3_headers` | full | |
| core 8.1.1 | discovery: storage link on relevant responses; up link; Prefer `PreferLinkRelations` MAY | `metaLinks`, `c5_1_2_storageLink`, `c6_2_up` | full | Storage link, `up` and the link relations on relevant responses. The `Prefer` link-relation filter is a MAY (a permission) and states no requirement. |
| core 8.1.1 | metadata types table (System Managed / Core / User-Defined) | `systemRels`, `Res.userLinks`, `Policy.clientModifiable` | simplified | System-managed: linkset, type (and representations / modified, which are not links in the model); core: up governed by the move support; items not writable. |
| core 8.1.1 | Allow advertises GET and PATCH; Accept-Patch JSON Patch; PUT / other formats MAY, then advertised | `serveLinkset`, `c8_1_1_linksetRead` | full | |
| core 8.1.1 | Clients SHOULD NOT assume PUT ... MUST handle 405 / 415 gracefully | - | omitted | Client behaviour; no formal content. |
| core 8.1.1 | ETag on GET / HEAD of linkset | `c8_1_1_linksetRead` | full | |
| core 8.1.1 | PATCH with JSON Patch MUST be supported | `c8_1_1_patchSupported`, `Policy.jsonPatch` | parameter | RFC 6902 itself is a parameter (a toy replace/test implementation in `Examples`). |
| core 8.1.1 | PUT on linkset if advertised, else 405 | `c8_1_1_put405`, `put_linkset_unsupported` | full | |
| core 8.1.1 | MAY restrict modifications; MUST preserve links the client may not modify; up-link writers MUST describe MoveResource | `c8_1_1_preserve`, `linksetUpdate`, `MoveCapabilityTruthful` | full | |
| core 8.1.1 | Lifecycle: deleting a resource removes its linkset | `c8_1_1_lifecycle` | full | By construction (linksets are derived). |
| core 8.2 | inputs: target container, identity hint, content | `Req.target`, `Req.hint`, `Req.body` | full | |
| core 8.2 | identity generation (uniqueness), membership update, metadata initialisation | `create`, `Policy.mint` | full | A minted identifier that already exists gives Conflict. |
| core 8.2 | responses Created / Target Not Found / Not Permitted / Unknown Requester / Conflict / Unknown Error | `create`, `deny`, `c8_2_notFound`, `statusOf` | full | Unknown Error never arises in the model. |
| core 8.2 | POST to a container; Link headers for user metadata; server-managed metadata generated, not overridden | `clientLinks`, `c8_2_serverManaged`, `post_cannot_override` | full | |
| core 8.2 | 201 with Location; Link up, linkset (type), SHOULD type | `c8_2_created`, `post_data_example` | full | |
| core 8.2 | create container with `Link: <lws#Container>; rel="type"`; data resource with body and Content-Type | `create`, `post_container_example` | full | Data resource without Content-Type: 400 (choice). |
| core 8.2 | single-level creation only (note) | `create` | full | |
| core 8.2 | POST not idempotent; linkset created before success | `create` | full | |
| core 8.3 | read: content for data resources, listing for containers (MAY filter); outcome | `readResource`, `readContainer` | full | |
| core 8.3 | MUST distinguish types via metadata; Link linkset / up / type; atomic reads | `c8_3_headers`, `c8_3_readNoChange` | full | |
| core 8.3 | GET data resource: 200, Content-Type stored type, ETag | `c8_3_contentType`, `get_file_example` | full | |
| core 8.3 | range requests MUST be supported (RFC 7233) | `ByteRange`, `ByteRange.resolve`, `resolveRanges`, `sliceContent`, `readData`, `c8_3_range`, `get_range_first`, `get_range_clauses`, `get_range_unsatisfiable` | full | Byte ranges (`first-last`, `first-`, `-length`, several at once) answered with 206 and the satisfied ranges, 416 when none is satisfiable, 200 when the header is ignored (invalid spec), as RFC 7233 sections 2.1, 3.1, 4.1 and 4.4 state. The octets of a resource are the characters of its stored content; the multipart framing of several ranges is the list `Resp.ranges`. |
| core 8.3 | container listing in LWS profile: ids, types, representations, sizes, modified | `c7_1_rep`, `get_container_example` | full | |
| core 8.3 | HEAD: same headers as GET, no body | `c8_3_head`, `head_file` | full | |
| core 8.3 | SHOULD conditional requests; 304 | `readResource`, `Policy.notModifiedSince`, `Req.ifModifiedSince`, `c8_3_modifiedSince`, `get_not_modified`, `get_if_modified_since` | parameter | If-None-Match (entity tags) and If-Modified-Since (date validator) give 304; the date comparison of RFC 9110 is the explicit field `Policy.notModifiedSince`. If-Match on writes is in the update and delete rows. |
| core 8.4 | update: PUT replace / PATCH partial; concurrency constraint rejection | `update` | full | |
| core 8.4 | PUT/PATCH on a resource change content only | `c8_4_contentOnly` | full | |
| core 8.4 | `Prefer: set-linkset`: if supported interpret links; otherwise ignore or 501 | `setLinksetRequest`, `c8_4_setLinkset` | full | Partial update for PATCH is modelled as for PUT (the client links replace the modifiable ones). |
| core 8.4 | PUT errors 412 / 404 / 403 / 401 / 400 | `update`, `put_precondition_failed`, `put_errors` | full | |
| core 8.4 | PATCH MUST minimally support JSON Patch | `Policy.contentPatch`, `c8_1_1_patchSupported` | parameter | Applying a JSON Patch to content of a media type is a parameter. |
| core 8.4 | metadata update by PUT / PATCH on the linkset | `serveLinkset`, `put_linkset_example` | full | |
| core 8.4 | conditional requests on linksets: failed precondition MUST give 412 | `c8_4_linkset412` | full | |
| core 8.5 | delete: removes content, metadata, membership; containers empty unless recursive | `delete`, `c6_3_deletion` | full | |
| core 8.5 | If-Match MAY; 409 for non-empty non-recursive; recursive by `Depth: infinity` MAY | `c8_5_nonEmpty`, `delete_recursive` | full | Recursive request on a server without support: 409 (choice). Deleting the root: 409 (Observation 9). |
| core 8.5 | success 204; SHOULD conditional | `c8_5_204` | full | |
| core 8.5 | unauthorized: 403 / 401, MAY 404 | `c8_5_auth`, `delete_unauthorized` | full | |
| core 8.6 | move = change of the up link via the linkset; server derives the move | `requestedMove`, `linksetUpdate` | full | |
| core 8.6 | supporting servers MUST describe MoveResource; others MUST reject with 4xx and MUST NOT describe it | `c8_6_unsupported`, `MoveCapabilityTruthful`, `storage_description_no_move` | full | |
| core 8.6 | JSON Patch MUST be supported; SHOULD If-Match; MAY require (428) | `serveLinkset`, `Policy.requireConditional` | full | |
| core 8.6 | destination MUST be an existing container; patch leaving no up link rejected | `c8_6_destination`, `c8_6_noUp`, `move_remove_up` | full | |
| core 8.6 | other storages MAY be rejected | `linksetUpdate` | informative | A pure permission (MAY reject a move to another storage). The reference server rejects it with 409 (one storage per model). |
| core 8.6 | effect: atomic remove / add; SHOULD totalItems; MUST update both ETags | `c6_3_move`, `c8_6_etags` | full | totalItems is computed from items. |
| core 8.6 | content and user metadata unaffected; preserve non-modifiable links; auxiliary resources stay bound | `c8_6_content`, `c8_1_1_preserve` | full | |
| core 8.6 | MUST reject integrity violations; no move into self / descendant | `c8_6_cycle`, `c6_3_integrity`, `move_cycle_example` | full | |
| core 8.6 | identity: SHOULD preserve; SHOULD declare; non-preserving: 200, linkset with new anchor, Content-Location; SHOULD 301 at old identifiers | `doMove`, `c8_6_newIdentifier`, `move_renaming_example` | full | 301 also for the old linkset identifiers. |
| core 8.6 | containers: MAY; indicated by `appliesTo` Container; descendants move with it | `MoveCapabilityTruthful`, `move_container`, `move_container_renaming` | full | Non-preserving container moves relocate every descendant by `Policy.relocate`. |
| core 8.6 | authorization: delete on the moved resource (recursive for containers) and create in destination; whole subtree, never partial | `c8_6_auth`, `move_needs_both_authorizations` | full | |
| core 8.6 | SHOULD single Move activity | `c8_6_moveActivity`, `move_activity` | full | |
| core 8.7 | status mapping table (seven rows) and 404 instead of 403 | `statusOf`, `responseOfStatus`, `statusOf_roundtrip`, `c8_7_payload`, `c8_7_401` | full | 409 (Conflict) and 500 (Unknown Error) added from 8.5 / 8.6 and the model's choice. |
| core 9 | notification data model and subscriptions; delivery in suites | `Notify` | full | Delivery channels out of scope. |
| core 9.1 | MAY support; MUST advertise NotificationService with serviceEndpoint and subscriptionType array | `validNotificationService`, `c9_1_advertised`, `example4_notification` | full | |
| core 9.1 | Example 4 | `example4`, `example4_not_storage_description` | full | Example 4 is not a conforming storage description (Observation 1). |
| core 9.2 | notification = JSON-LD with Notification type wrapping AS2 activity | `notificationOf`, `validNotification` | full | |
| core 9.2.1 | envelope: type Notification, storage URI, activity object or array | `validNotification`, `example5_valid` | full | |
| core 9.2.2 | activity: AS2 conformance; id, type (array with an AS2 activity type), object (id URI, type array), published RFC 3339; optional actor / target / origin URIs | `validActivity`, `validActivityObject`, `as2ActivityTypes`, `isRfc3339`, `activity_type_checked` | parameter | General AS2 conformance is a parameter (`as2Valid`); the activity-type list is copied; RFC 3339 day-of-month limits not checked. |
| core 9.2.3 | MUST support Create (target), Update, Delete (origin); Move (origin, target, object after the move) for move-capable servers; others MAY | `eventWellFormed`, `eventConsistent`, `Store.events`, `create_notification`, `move_activity` | full | |
| core 9.2.4 | batching | `notificationOf`, `example6_valid` | full | |
| core 9.3 | authenticated POST to the endpoint in the LWS JSON-LD media type | `subscribe` | full | |
| core 9.3.1 | request: type in subscriptionType, topic array of URIs; extra fields MAY | `validSubscriptionRequest`, `example7_valid`, `example7_wrong_type` | full | |
| core 9.3.2 | scope: container recursive, data resource only itself | `inScope`, `subscription_scope` | full | |
| core 9.3.3 | reject without read access to all topics; enforce at delivery; stop for revoked resources; SHOULD NOT terminate unless all lost | `subscribe`, `deliverable`, `c9_3_3_delivery`, `mayTerminate`, `subscription_authorization`, `subscription_termination` | full | |
| core 9.3.4 | response media type; `type` equal to request; `subscription` URL | `validSubscriptionResponse` | full | Success status not stated; 201 chosen. |
| core 9.3.5 | each suite has a subscription type string used in both places | `NotificationSuite`, `requestUsesSuite` | full | |
| core 10.1 | storage description serializable as `application/cid`; container representation MUST support LWS JSON-LD | `cidMediaType`, `lwsJsonLd` | full | |
| core 10.1.1 | LWS profile for JSON-LD: compacted with the LWS context and meeting the requirements | `conformsLwsProfileJson` | parameter | Compaction is a parameter. |
| core 10.1.1 | other RDF media types conform iff RDF isomorphic to the JSON-LD form | `conformsLwsProfileRdf`, `isomorphicVia`, `toTriples` | simplified | Isomorphism with a supplied blank-node bijection; RDF parsing of the other formats is not modelled; the RDF reading of the JSON-LD form is inferred from 7.1.4. |
| core 10.1.2 | honor LWS JSON-LD on containers; Content-Type with profile; profile requested ⇒ conforming response with same profile; MUST NOT select unproducible | `c10_1_2_negotiation`, `selectMedia`, `c10_1_2_selection`, `selectMedia_honors_lws`, `selectMedia_turtle` | full | q-values are not modelled. |
| core 10.1.2 | SHOULD `Vary: Accept` | `Resp.vary`, `readContainer` | full | |
| core 10.1.3 | SHOULD paginate large containers | `Policy.pageSize` | full | |
| core 10.1.3.1 | link-based; page body only current items; id/type/totalItems for full membership | `containerRepPage`, `pageOf`, `pagesOf` | full | |
| core 10.1.3.2 | first MUST; last MAY; next MUST unless last; prev MAY, MUST NOT on first; URIs opaque | `pageLinks`, `paginationOk`, `c10_1_3_links` | full | |
| core 10.1.3.3 | first page at the resource URI; MAY direct page access; 200; SHOULD totalItems across pages | `readContainer`, `pageTarget` | full | |
| core 10.1.3.4 | paginated container example | `photos_first_page`, `photos_middle_page`, `photos_last_page` | full | Five photos instead of 150. |
| core 11 | context URL and SHA2-256 digest ("TODO") | `lwsContextUrl`, `ContextCheck` | parameter | Digest not yet published; hash function is a parameter. |
| core 12, 13 | Resource Identification, Portability ("left intentionally blank") | - | informative | Both sections are empty ("this left intentionally blank"). |
| core 14, 15 | Security and privacy considerations (non-normative; some MUST / SHOULD wording restates 8.6 and 9.3.3) | `c8_6_auth`, `deliverable`, `activityOf` (actor omitted) | simplified | Non-normative; the restated requirements are covered where they are normative. |
| OIDC 1-3 | introduction, conformance, terminology | `CredentialIds`, `Jwt` | full | Terms delegated to OAuth / OIDC / CID / JWT. |
| OIDC 4 | ID Token: no `none`; sub / iss / azp as identifiers; aud includes client id and target audiences | `algOk`, `oidcIds`, `oidcSerializationOk`, `oidcEx1_serialization`, `oidc_alg_none`, `oidc_aud_without_client` | full | The "additional target audiences" are an argument. |
| OIDC 4 | Example 1 | `oidcEx1` | full | |
| OIDC 5 | trust relationship; without it dereference sub, valid CID doc with id = sub; service with endpoint = iss and type lws#OpenIdProvider; OIDC Discovery for the JWK; OIDC Core 3.1.3.7 | `OidcEnv`, `oidcValidate`, `oidcEx1_valid`, `oidc_wrong_service_type`, `oidc_trusted_skips_cid` | parameter | Discovery, signatures, 3.1.3.7, dereferencing and CID validity are parameters; the procedure itself is full. |
| OIDC 5 | Example 2 | `oidcEx2` | full | |
| OIDC 6 | token type `urn:ietf:params:oauth:token-type:id_token` | `oidcTokenType` | full | |
| OIDC 7, 8 | security / privacy considerations (non-normative) | - | informative | Non-normative sections; they contain no BCP 14 keyword. |
| SAML 1-3 | introduction, conformance, terminology | `SamlToken` | full | |
| SAML 4 | signed; NameID / Issuer / Recipient as identifiers; Audience element; SHOULD include client id and targets | `samlIds`, `samlSerializationOk`, `samlEx1_serialization` | simplified | XML parsing is a parameter: the token is the record of the parsed elements. |
| SAML 4 | Example 1 | `samlEx1` | full | |
| SAML 5 | out-of-band trust; signature validated per SAML Core 5 | `samlValidate`, `samlEx1_valid`, `saml_unsigned_untrusted` | parameter | Trust and signature validation are parameters. |
| SAML 6 | token type `urn:ietf:params:oauth:token-type:saml2` | `samlTokenType` | full | |
| SAML 7, 8 | considerations (non-normative) | - | informative | Non-normative sections; they contain no BCP 14 keyword. |
| CID 1-3 | introduction (HTTPS and DID subjects), conformance, terminology | `CredentialIds`, `toyUri` (accepts `did:`) | full | |
| CID 4 | no `none`; sub / iss / client_id identifiers with the same URI; aud includes target AS; exp; iat | `selfIssuedIds`, `selfIssuedSerializationOk`, `cidEx1_serialization`, `cid_requires_exp_iat` | full | |
| CID 4 | Example 1 | `cidEx1` | full | |
| CID 5 | trust or dereference sub to a valid CID doc with id = sub; reject `none`; validate all claims; kid → verification method (CID 3.3); RFC 7515 5.2; current time before exp, MAY leeway | `CidEnv`, `selfIssuedValidate`, `toySelectVm`, `cidEx1_valid`, `cid_rejections` | parameter | Verification-method retrieval, signatures, dereferencing and CID validity are parameters; the procedure itself is full (Observations 11, 12). |
| CID 5 | Example 2 | `cidEx2` | full | |
| CID 6 | token type `urn:ietf:params:oauth:token-type:jwt` | `cidTokenType`, `token_types_distinct` | full | |
| CID 7, 8 | considerations (non-normative) | - | informative | Non-normative sections; they contain no BCP 14 keyword. |

## Validation

- Section 5 Examples 1, 2, 3: `example1_conforms`, `example2_conforms`, `example3_conforms`, `example1_root`, `example1_no_move`, `example2_move`; negative checks `type_case_sensitive`, `context_order`, `move_defaults`.
- 7.1.4: the JSON-LD tab is a valid representation in the LWS profile (`example714_valid`), its RDF reading is isomorphic to the N-Triples tab (`example714_isomorphic`), and the reference server's listing of the fixture matches it (`example714_matches_server`).
- 8.2: data resource and container creation responses, the 404 example, override of server-managed links (`post_data_example`, `post_container_example`, `post_missing_container`, `post_cannot_override`).
- 8.3: GET a file, HEAD, 304, GET a container, filtered listing, 406 for Turtle-only (`get_file_example`, `head_file`, `get_not_modified`, `get_container_example`, `listing_filtered`, `turtle_only_406`).
- 8.4: PUT with matching / failing If-Match, 404 / 401 / 403, linkset GET and PUT examples (`put_example`, `put_precondition_failed`, `put_errors`, `get_linkset`, `put_linkset_example`, `put_linkset_unsupported`).
- 8.5: the three DELETE examples and authorization (`delete_example`, `delete_nonempty`, `delete_recursive`, `delete_unauthorized`).
- 8.6: the three move examples (`move_preserving_example`, `move_renaming_example`, `move_cycle_example`) and container moves, rejections, authorization, removing the up link, guarded patch, Move activity (`move_container`, `move_container_renaming`, `move_rejections`, `move_needs_both_authorizations`, `move_remove_up`, `move_guarded`, `move_activity`).
- 10.1.3.4: first, middle and last page (`photos_first_page`, `photos_middle_page`, `photos_last_page`).
- Section 9 Examples 4 to 7 (`example4_notification`, `example4_not_storage_description`, `example5_valid`, `example6_valid`, `example7_valid`, `example7_wrong_type`), notifications from server events and subscriptions (`create_notification`, `subscription_authorization`, `subscription_scope`, `subscription_termination`).
- Every server example above that ends in `serveOk ... = true` checks that the reference server satisfies all 38 transition clauses of `serverClauses` (atomicity, integrity preservation, and every per-section clause) on that request; the fixtures satisfy containment integrity (`s1_integrity`, `s0_integrity`).
- Authentication suites: Examples 1 and 2 of OIDC and CID, Example 1 of SAML, validated with stand-in parameters, plus rejection cases for each step class.
- Proved structural facts: `moveCapabilityTruthfulB_iff`, `listingOkB_iff`, `strEq_iff`, `strIn_iff`, `statusOf_roundtrip`, `selectMedia_honors_lws`. There is no official test suite.

## Stated claims not proved

- That the reference server satisfies `ServerClauses` for every state and request: checked on the examples only, not proved in general.
- 6.3 "maintain containment integrity at all times": preservation by the reference server is checked on every example (`c6_3_integrity` inside `serveOk`), not proved for all requests.
- That the fuel of `ancestorsF` (number of resources) finds every cycle on a finite store.
- 8.6 note: a move cannot be reduced to create then delete (identifier and atomicity argument): informal, not stated as a theorem.
- That all pages of a paginated listing together list exactly the visible members (`pagesOf`): not proved.

## Observations

1. "A storage description resource MUST contain a StorageRoot service" (5.1.4) and "The @context property MUST be an array starting with the URIs https://www.w3.org/ns/cid/v1 and https://www.w3.org/ns/lws/v1" (5.1.5), but Example 4 (9.1) has `"@context": ["https://www.w3.org/ns/lws/v1"]` and only a NotificationService. Choice: the rules are kept; `example4_not_storage_description` shows the example fails them. Rating: narrow (example).
2. "The set MUST contain a service whose type equals StorageRoot" (5.1.1), while a service `type` "MUST be a string or a set of strings". Choice: "equals" read as for the storage `type` (a string equal to, or a set containing, `StorageRoot`); the same for `MoveResource` and `NotificationService`. Rating: narrow (ambiguity).
3. "MUST describe a capability whose type equals MoveResource" (5.1.3): nothing says what holds when a description lists several MoveResource capabilities with different `appliesTo` or `preservesIdentifier`. Choice: the first one is read. Rating: narrow (ambiguity).
4. "All responses to GET and HEAD requests targeting storage resources MUST include a Link header whose target is the canonical URI of the storage" (5.1.2) versus "Servers MUST include a Link header with rel="https://www.w3.org/ns/lws#storage" on relevant responses" (8.1.1). Read literally, 5.1.2 also covers 401 / 403 / 404 answers, which would disclose the storage to unauthenticated clients. Choice: successful responses only. Rating: possible defect in normative text (two different scopes for the same requirement).
5. "Storage MAY function as a root container" (6.1) together with "Requests for the storage URI MUST return a document that conforms to the storage description resource data model ... unless content negotiation requires a different format" (5.1.2): when the storage URI is the root container, a GET must return both a storage description and a container listing. Choice: a request for the LWS JSON-LD media type gets the container, anything else the description. Rating: narrow (ambiguity).
6. Contained resource `type`: "MUST be "DataResource" or "Container", or an array containing at least one of these two strings" (7.1.2): an array containing both is allowed by the text. Choice: allowed; the `representations` requirement applies whenever DataResource is named. Rating: narrow (ambiguity).
7. "id: The URI of the container" (7.1.1), while the 7.1.4 example and the 8.3 / 10.1.3.4 examples use relative references (`"id": "/alice/notes/"`). Choice: ids in representations are URI references, resolved against the request URI for the RDF reading. Rating: narrow (example).
8. Byte counts in the examples do not agree with the contents shown: the 8.3 GET response says `Content-Length: 34` for a body of 58 bytes, and the 8.2 POST says `Content-Length: 47` for a 43-byte body (also listed with `"size": 47` in 7.1.4). Choice: sizes not compared with the example bodies. Rating: narrow (example).
9. The document does not say what happens on DELETE of the storage root, although "Every LWS storage has a storage root" (6.1) and "The storage root ... does not have a parent" (3). Choice: 409. Rating: narrow (gap).
10. "A success response is not defined for the create resource operation. See instead created." (3, Feature at Risk), while 8.7 maps "Success (read or update, returning data)" and a separate "Deleted" row, and the read / update / delete operations list their responses only as "a notification of failure". Choice: `responseAllowed` admits Target Not Found and Conflict for all operations. Rating: narrow (gap).
11. OIDC 5 and CID 5: "In the absence of a pre-existing trust relationship, the validator MUST dereference the sub (subject) claim", followed by unconditional steps that use "the subject's controlled identifier document". With a pre-existing trust relationship there is no such document. Choice: OIDC skips the CID steps when trust exists and keeps Discovery and 3.1.3.7; the CID suite always dereferences (the key exists only in the CID document) and skips only the CID validity check. Rating: possible defect in normative text (the trusted path is not defined).
12. CID 5: "The verifier MUST use the kid (key ID) value from the signed JWT header to identify a verification method ... This process is described in [CID-1.0] Section 3.3." CID 3.3 retrieves a verification method by its URL, while Example 1's `kid` is `c1f52577`, not a URL, and the suite names no verification relationship. Choice: a parameter (`selectVm`); the example stand-in matches `publicKeyJwk.kid` or the `#kid` fragment under `authentication`. Rating: possible defect in normative text (the mapping from `kid` to a verification method is not defined).
13. Audience rules differ between the suites: OIDC 4 "The aud claim MUST include the client identifier and any additional target audience"; SAML 4 "The saml:Audience element SHOULD include a client identifier and any additional target audience"; CID 4 "The aud claim MUST include the target authorization server" (no client identifier, since it equals the subject). Choice: each as written. Rating: narrow (difference between documents, possibly intended).
14. 9.2.2 requires each activity to "conform to the Activity Streams 2.0 data model", whose `id` is an IRI, but also says "id — REQUIRED. A string uniquely identifying the activity", and Examples 5 and 6 use bare UUIDs (`"ec4dcc48-6581-..."`). Choice: any string is accepted; AS2 conformance is a parameter. Rating: narrow (example / ambiguity).
15. The OIDC and CID Example 1 headers contain `kty` and `crv`, which are JWK members, not registered JWS header parameters. Choice: copied as given; they are not checked. Rating: narrow (example).
