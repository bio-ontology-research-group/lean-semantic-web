# Linked Data Platform 1.0: Lean translation coverage

## Documents

- Linked Data Platform 1.0, W3C Recommendation 26 February 2015, http://www.w3.org/TR/2015/REC-ldp-20150226/ (latest: http://www.w3.org/TR/ldp/; editors Speicher, Arwe, Malhotra). Saved: `$DATA/semweb-audit-scratch/full/ldp/src/ldp.html` (text copy `ldp.txt`).
- The LDP vocabulary, http://www.w3.org/ns/ldp (Turtle, `dcterms:created` 2015-02-26). Saved: `.../src/ldp.ttl`.
- Errata page linked from the Recommendation (archived wiki, last modified 28 November 2018). Saved: `.../src/errata.html`. One erratum: a superfluous normative reference for Accept-Post (7.1); no formal content, nothing to change in the model.
- Lean files: `Owl2Verify/SemWeb/Full/Ldp.lean` (umbrella, imports every part) and `Owl2Verify/SemWeb/Full/Ldp/{Core,Ontology,Server,Clauses,Proofs,Proofs2,Proofs3,Proofs4,Proofs5,Misc,Examples,Examples2}.lean`, namespace `Owl2Verify.SemWeb.Full.Ldp`. The module imports no other `Owl2Verify` module: RDF terms and graphs and a small HTTP request/response model are defined locally. There is no earlier fragment module or audit report for LDP, so every observation below is new.

## Summary

- Inventory: 139 items (87 full, 27 simplified, 7 parameter, 18 omitted). One row per numbered clause (a clause with two separate obligations has two rows), one row per Section 2 term, and one row per group of examples.
- Lean: 4296 lines in 13 files; 207 theorems (no `example` declarations), of which 50 are `decide +kernel` checks on the executable model (Examples 1 to 25 and checks for clauses without examples), 11 are checks of the vocabulary data, and the rest are proofs. Main result: `serve_conforms` (Misc): the reference server `serve` satisfies all 42 transition clauses (`ServerClauses`) for every policy, state and request. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`; every theorem depends at most on `propext`, `Classical.choice`, `Quot.sound`.
- How the translation is organised: the MUST / MUST NOT clauses (and the SHOULD clauses with checkable content) are `Prop`-valued predicates about ANY server transition (state before, request, response, state after) in `Clauses`; `Server` is one executable server; `Proofs*` and `Misc` prove that this server satisfies each clause. So each clause predicate is a translation of the text, and the server shows the clauses can be met together.
- The three most important limits, in plain words: (1) HTTP itself, Turtle and JSON-LD parsing and writing, URI resolution, the patch languages and the server's own content constraints are parameters (`Policy`, `Req.patch`); requests and responses are records of the headers the clauses mention, not bytes, and content negotiation is reduced to q-values over the two RDF media types. (2) Several clauses are translated in one strong or one narrow reading: the `constrainedBy` link is required on every 4xx answer to POST, PUT, PATCH; hint handling (5.2.1.5) is proved only for `include` of the minimal-container portion, other hints are checked on examples; PUT is proved to replace only the triples that are not LDP-server-managed. Client obligations and most SHOULDs about vocabulary use have no formal content and are listed as omitted or as predicates checked on examples. (3) Where the document leaves behaviour open (no requested interaction model, several `insertedContentRelation` triples, membership triples after a configuration change, conflicting hints) the model makes one documented choice, and four of the document's examples (8, 10, 14, 16) cannot be reproduced literally because they disagree with other examples or clauses (Observations 5, 9, 10).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction (non-normative) | - | omitted | Non-normative prose; no formal content. |
| 2 | Link (relationship between two resources by URI) | `Link` (HTTP Link header value), `Triple` | simplified | Only the HTTP `Link` header is a datatype; the abstract notion is not. |
| 2 | Linked Data (Berners-Lee) | - | omitted | Definition delegated to LINKED-DATA; no formal content. |
| 2 | Client | `Req` (request record) | simplified | A client is the producer of `Req` values; its behaviour is not modelled except 4.3.1.11. |
| 2 | Server | `Server`, `serve` | simplified | Request / response over a state; connections and intermediaries are not modelled. |
| 2 | LDP Resource (LDPR) | `Res`, `Model`, `LdpClass.resource` | full | A hosted resource with its interaction model. |
| 2 | LDP RDF Source (LDP-RS) | `Model.isRS`, `Res.graph` | full | State is an RDF graph. |
| 2 | LDP Non-RDF Source (LDP-NR) | `Model.nonRdfSource`, `Res.body`, `Res.media` | full |  |
| 2 | LDP Container (LDPC) | `Model.isContainer` | full |  |
| 2 | LDP Basic / Direct / Indirect Container | `Model.basic/.direct/.indirect`, `readConfig` | full |  |
| 2 | Membership | `Res.members`, `Config` | full |  |
| 2 | Membership triples (two patterns) | `Config.triple`, `Config.shape`, `membership_patterns`, `membershipTriples` | full | Pattern 1 `memberOf = false`, pattern 2 `memberOf = true`. |
| 2 | Membership predicate | `Config.rel` | full |  |
| 2 | Containment | `Res.parent`, `deleteState`, `table_delete_ldpc` | full |  |
| 2 | Containment triples | `containmentTriples`, `containmentShape`, `stored_split` | full |  |
| 2 | Minimal-container triples | `minimalContainerTriples`, `stored_split`, `containment_minimal_disjoint` | full | As the document: all stored triples minus containment and membership triples (membership triples are kept apart in `Res.members`). |
| 2 | LDP-server-managed triples | `managedShape`, `managedNow`, `serverManagedTriples` | simplified | Containment and membership triples only (the two examples the document gives); other server constraints enter through `Policy.acceptable`. |
| 2.1 | Namespace `http://www.w3.org/ns/ldp#` and prefixes | `ns`, `ldp`, `V.*` | full | Prefixes other than `ldp:` are expanded in the examples. |
| 3 | Status of sections (normative / non-normative) | - | omitted | Editorial list; it omits section 8 and numbers Security Considerations 8 (Observation 13). |
| 3 | Conforming LDP client | - | omitted | Client obligations are listed individually (4.3.1.7, 4.3.1.8, 4.3.1.11, 4.3.1.13); no bundle. |
| 3 | Conforming LDP server (sections 4 and 5 when serving LDPRs / LDPCs; other resources unconstrained) | `ServerClauses`, `serve_conforms`, `serve` (404 branch) | full | The reference server satisfies every transition clause; requests to unhosted URIs get 404 and no LDP headers. |
| 4.2.1.1 | Servers MUST be HTTP/1.1 conformant | `Req`, `Resp` | parameter | Delegated to RFC 7230; only the headers the clauses mention are modelled. |
| 4.2.1.2 | Servers MAY host a mixture of LDP-RS and LDP-NR | `Model`, `serve` | full | `srv` states in `Examples2` mix both. |
| 4.2.1.3 | ETag on representations and successful HEAD | `c4_2_1_3`, `serve_c4_2_1_3` | full | Entity tag = counter value; weak / strong is not distinguished. |
| 4.2.1.4 | Link rel=type `ldp:Resource` on all responses to an LDPR | `c4_2_1_4`, `serve_c4_2_1_4` | full |  |
| 4.2.1.5 | Base URI = Request-URI / created resource URI | `c4_2_1_5`, `serve_c4_2_1_5`, `Resp.baseUri` | full | Resolution itself is `Policy.resolve` (parameter). |
| 4.2.1.6 | `ldp:constrainedBy` link on requests refused for constraint violation | `c4_2_1_6`, `serve_c4_2_1_6` | simplified | Added on every 4xx response to POST, PUT, PATCH on an LDPR (the document's example); the constraints document itself is `Policy.constraints` (parameter). |
| 4.2.2.1 | GET supported | `c4_2_2_1`, `serve_c4_2_2_1` | full |  |
| 4.2.2.2 | GET carries the headers of 4.2.8 | `c4_2_2_2`, `OptionsHeaders`, `serve_c4_2_2_2` | full |  |
| 4.2.3 | POST on LDPRs: optional, no new requirements | `allowed` (POST only on containers) | simplified | A non-container answers POST with 405; the document leaves it open. |
| 4.2.4 | PUT optional; constraints advertised | `Policy.supportsPut`, `allowed` | full |  |
| 4.2.4.1 | PUT replaces the entire persistent state; MAY ignore managed / special properties | `c4_2_1_PutReplace`, `serve_putReplace`, `replaceRs` | simplified | Replacement of the non-managed stored triples is proved; the managed triples are kept and must match the entity (the server never ignores them, it refuses). |
| 4.2.4.1 | More sophisticated merges MUST use PATCH | `doPatch` | full | PATCH is the only merge operation. |
| 4.2.4.2 | SHOULD allow updates without knowledge of server constraints | `put_roundtrip`, `put_replaces` | simplified | Checked on examples only (SHOULD, depends on `Policy.acceptable`). |
| 4.2.4.3 | PUT changing server-managed properties MUST fail 4xx | `c4_2_4_3`, `serve_c4_2_4_3` | full | 409. |
| 4.2.4.3 | SHOULD give a response body naming the properties | - | omitted | SHOULD on free-form response bodies. |
| 4.2.4.4 | PUT with content the server will not persist MUST fail 4xx | `c4_2_4_4`, `serve_c4_2_4_4`, `Policy.acceptable` | parameter | The server's own constraint is a parameter. |
| 4.2.4.5 | 412 on ETag mismatch when no other error | `c4_2_4_5a`, `serve_c4_2_4_5a`, `put_ifmatch` | full | 412 is "Precondition Failed" in RFC 7232; the document writes "Condition Failed" (Observation 12). |
| 4.2.4.5 | 428 when a required precondition is the only missing thing | `c4_2_4_5b`, `serve_c4_2_4_5b`, `Policy.requireIfMatch`, `put_ifmatch` | full |  |
| 4.2.4.5 | Clients SHOULD use If-Match; servers SHOULD require it | `Policy.requireIfMatch`, `put_ifmatch` | simplified | Server side is a policy flag; the client SHOULD is not modelled. |
| 4.2.4.6 | Servers MAY create by PUT | `put_no_create`, `serve_c5_2_4_2` | simplified | Not offered by the reference server (a MAY). |
| 4.2.5 | DELETE optional; no blanket requirement | `doDelete`, `deleteState` | full |  |
| 4.2.6.1 | HEAD supported, same headers as GET | `c4_2_6_1`, `serve_c4_2_6_1`, `doGet_head` | full | The note's "same headers as GET" is proved as equality of the whole HEAD response with the GET response minus entity. |
| 4.2.7.1 | PATCH servers MUST send Accept-Patch on OPTIONS | `c4_2_7_1`, `serve_c4_2_7_1` | full |  |
| 4.2.7 | PATCH semantics (RFC 5789 patch documents) | `Req.patch`, `doPatch` | parameter | The patch language is delegated; a patch is a partial function on graphs. |
| 4.2.8.1 | OPTIONS supported | `c4_2_8_1`, `serve_c4_2_8_1` | full |  |
| 4.2.8.2 | `Allow` header lists the supported methods | `c4_2_8_2`, `c4_2_8_2'`, `allowList`, `serve_c4_2_8_2` | full | 405 iff method not in Allow. |
| 4.3.1.1 | RS MUST be a conforming LDPR; client MAY infer rdf:type ldp:Resource | `c4_3_1_1`, `Model.typeLinks`, `LdpClass.isA` | full | The inference is not materialised (as the clause allows). |
| 4.3.1.2 | SHOULD have at least one explicit rdf:type | `c4_3_1_2` | simplified | Predicate only, checked on examples; not enforced. |
| 4.3.1.3 | MAY have rdf:type ldp:RDFSource | - | omitted | MAY; nothing to check. |
| 4.3.1.4 | MUST provide an RDF representation for LDP-RS | `c4_3_1_4`, `serve_c4_3_1_4` | full |  |
| 4.3.1.5 | SHOULD reuse existing vocabularies | - | omitted | No formal content. |
| 4.3.1.6 | SHOULD use standard vocabularies | - | omitted | No formal content. |
| 4.3.1.7 | Clients MUST assume multiple rdf:type triples | `multiple_types` | simplified | Witness that the state model allows it; the epistemic obligation is not a Prop. |
| 4.3.1.8 | Clients MUST assume rdf:type values change | `types_change` | simplified | Witness. |
| 4.3.1.9 | Clients SHOULD assume the predicate set is open | - | omitted | Epistemic client assumption. |
| 4.3.1.10 | Servers MUST NOT require inferencing; LDP content explicit | `c4_3_1_10`, `serve_c4_3_1_10` | full | Containment and membership triples are explicit in the unhinted representation. |
| 4.3.1.11 | Client MUST preserve unchanged triples on PUT | `c4_3_1_11`, `put_roundtrip` | simplified | Predicate on (retrieved, changed, sent); round trip checked on an example. |
| 4.3.1.12 | Clients MAY give hints | `Req.prefer`, `Hints` | full |  |
| 4.3.1.13 | Clients MUST process responses that ignore hints | `select` (hint-ignoring branches) | omitted | Client obligation. |
| 4.3.2.1 | Turtle when Accept names text/turtle (ties go to Turtle) | `c4_3_2_1`, `negotiate`, `qOf`, `serve_c4_3_2_1`, `negotiation_cases` | full | Content negotiation of RFC 7231 is reduced to q-values with the most specific covering range, between the two RDF media types the server offers. |
| 4.3.2.2 | SHOULD respond text/turtle when Accept absent | `c4_3_2_2`, `serve_c4_3_2_2` | full |  |
| 4.3.2.3 | JSON-LD when Accept includes it, unless negotiation / Turtle | `c4_3_2_3`, `serve_c4_3_2_3` | full | Strictly higher quality than Turtle. |
| 4.3.2 | Turtle / JSON-LD syntax | `Resp.graph`, `Body.rdf` | parameter | Serialisation and parsing are outside the model. |
| 4.4.1.1 | NR MUST be a conforming LDPR | `c4_4_1_1` | full |  |
| 4.4.1.2 | NR MAY advertise ldp:NonRDFSource | `c4_4_1_2`, `serve_c4_4_1_2` | full | The reference server does. |
| 5.1 | Examples 1 and 2 (Basic Container) | `ex2_get`, `ex1_post`, `ex1_post_delete` | full |  |
| 5.1 | Examples 3 to 6 (net worth resource) | `ex4_nw` | full |  |
| 5.1 | Examples 7 to 10 (Direct Containers for assets and liabilities) | `ex8_assets`, `ex10_liabs`, `ex8_unhinted_differs` | simplified | Headers reproduced; the bodies only under a `Prefer` hint that omits membership triples, because the model's unhinted container representation contains them (as Examples 19 and 25 do). Observation 5. |
| 5.1 | Examples 11 and 12 (POST of a liability, the two new triples) | `ex12_post_liability`, `ex12_post_delete` | full |  |
| 5.1 | Examples 13 and 14 (net worth resource with the advisors Indirect Container) | `ex4_nw`, `nwFull`, `ex14_advisors` | simplified | Example 14 mixes the net worth resource and the container in one document, with a `DirectContainer` type link and without the asset and liability triples; the model checks the two resources separately. Observation 10. |
| 5.1 | Examples 15 and 16 (POST to the Indirect Container with Slug) | `ex16_post_advisor`, `ex16_post_delete`, `ex16_contains_not_member`, `ex16_links_differ` | simplified | Status, Location and the two new triples are checked; the `Link: RDFSource` header of Example 16 is not reproduced (the model sends `IndirectContainer`, as 5.2.1.4 requires). Observation 9. |
| 5.1 | Table: effects of completed requests | `table_basic_create`, `table_direct_create`, `table_indirect_create`, `table_delete_ldpc`, `serve_c5_2_5_1`, `serve_c5_4_3_1` | full | Non-normative table; its rows are theorems. |
| 5.1.1 | Retrieving only minimal-container triples | `select`, `Parts.sel`, `serve_c5_2_1_5` | full |  |
| 5.1.1 | Examples 17 and 18 | `ex18_minimal`, `ex17_parse` | full |  |
| 5.2.1.1 | LDPC MUST be a conforming LDP-RS; MAY infer ldp:RDFSource | `c5_2_1_1` | full |  |
| 5.2.1.2 | MAY have rdf:type ldp:Container | - | omitted | MAY. |
| 5.2.1.3 | SHOULD NOT use rdf:Bag, rdf:Seq, rdf:List | `c5_2_1_3` | simplified | Predicate, checked on examples; not enforced. |
| 5.2.1.4 | Link rel=type for the container type on all responses | `c5_2_1_4`, `serve_c5_2_1_4` | full |  |
| 5.2.1.4 | Valid container type URIs | `LdpClass.iri`, `Model.typeLinks` | full |  |
| 5.2.1.5 | SHOULD respect LDP-defined hints | `c5_2_1_5`, `serve_c5_2_1_5`, `select` | simplified | Respected for `include` of the minimal portion (proved); `omit`, mixed and conflicting hints checked on Examples 19-25 only. Conflicting hints are ignored (7.2.2.3 allows). |
| 5.2.2 | GET on LDPCs (per 4.2.2 and 5.2.1) | `doGet` | full |  |
| 5.2.3.1 | POST success: 201 and Location; no body | `c5_2_3_1`, `serve_c5_2_3_1` | full |  |
| 5.2.3.2 | Containment triple added; resource appears contained | `c5_2_3_2`, `serve_c5_2_3_2`, `commit` | full |  |
| 5.2.3.3 | Servers MAY accept non-RDF POST | `Policy.acceptNr`, `nr_post`, `nr_unsupported` | full |  |
| 5.2.3.4 | Honour requested interaction models, else fail | `c5_2_3_4`, `c5_2_3_4'`, `c5_2_3_4''`, `resolveModel`, `serve_c5_2_3_4`, `serve_c5_2_3_4'`, `serve_c5_2_3_4''`, `unhonourable_models` | full | The set of requested classes must have a most specific member; a requested class with no construction (e.g. NonRDFSource with an RDF body) fails. |
| 5.2.3.4 | No requested model: behaviour not constrained | `resolveModel` (empty list), `default_models` | simplified | Choice: RDF source for an RDF entity, LDP-NR otherwise. Observation 6. |
| 5.2.3.4 | Server's statement wins over content's rdf:type; LDPCs can create LDPCs | `server_statement_wins`, `create_container` | full |  |
| 5.2.3.4 | Interaction model fixed at creation (note) | `Res.model` | simplified | No operation of `serve` writes `Res.model` of an existing resource, but this is not stated as a theorem (see Stated claims not proved). |
| 5.2.3.5 | Servers allowing LDP-RS creation MUST accept text/turtle | `c5_2_3_5`, `Policy.AcceptsRdfOnPost`, `serve_c5_2_3_5` | full |  |
| 5.2.3.6 | SHOULD use Content-Type to determine format | `planPost` | simplified | Content type selects acceptance; an absent type is read as Turtle (6.2.6 allows inference). |
| 5.2.3.7 | Null relative URI denotes the created resource | `c5_2_3_7`, `serve_c5_2_3_7`, `Policy.resolve_null` | full | `resolve_null` is the assumed property of the parameter `resolve`. |
| 5.2.3.8 | SHOULD assign URI by server rules | `Policy.mint` | parameter |  |
| 5.2.3.9 | SHOULD allow creation without knowledge of constraints | - | omitted | No formal content. |
| 5.2.3.10 | MAY use Slug as a hint | `Req.slug`, `Policy.mint`, `ex16_post_advisor` | full |  |
| 5.2.3.11 | SHOULD NOT re-use URIs | `c5_2_3_11`, `serve_c5_2_3_11`, `Server.used`, `no_reuse` | full | A candidate in `used` is refused with 409. |
| 5.2.3.12 | Associated LDP-RS for a created LDP-NR with describedby link (context = the NR) | `c5_2_3_12`, `serve_c5_2_3_12`, `nr_post` | full |  |
| 5.2.3.13 | Servers supporting POST MUST send Accept-Post on OPTIONS | `c5_2_3_13`, `serve_c5_2_3_13` | full |  |
| 5.2.3.14 | Servers allowing LDP-RS creation MUST accept application/ld+json | `c5_2_3_14`, `serve_c5_2_3_14` | full | JSON-LD parsing is a parameter. |
| 5.2.4.1 | SHOULD NOT allow PUT to update containment triples (409) | `put_containment_refused`, `serve_c4_2_4_3` | full | The 409 follows from 4.2.4.3. |
| 5.2.4.2 | SHOULD NOT re-use URIs on PUT creation | `c5_2_4_2`, `serve_c5_2_4_2` | simplified | PUT never creates here. |
| 5.2.5.1 | Delete removes the containment triple | `c5_2_5_1`, `serve_c5_2_5_1` | full |  |
| 5.2.5.2 | Delete removes the associated LDP-RS | `c5_2_5_2`, `serve_c5_2_5_2`, `nr_delete` | full |  |
| 5.2.6 | HEAD on LDPCs (per 5.2.2, 5.2.8) | `c4_2_6_1` | full |  |
| 5.2.7.1 | PATCH RECOMMENDED for minimal-container triples | `doPatch`, `patch_cases` | full |  |
| 5.2.8.1 | LDP-NR with associated LDP-RS: same describedby link on responses | `c5_2_8_1`, `serve_c5_2_8_1`, `nr_get_options` | full |  |
| 5.3.1.1 | BC MUST be a conforming LDPC; client MAY infer ldp:Container | `c5_x_1_1` | full |  |
| 5.4.1.1 | DC MUST be a conforming LDPC | `c5_x_1_1` | full |  |
| 5.4.1.2 | DC SHOULD use ldp:member when no obvious predicate | `V.member`, `ex18Graph` | omitted | SHOULD about vocabulary choice. |
| 5.4.1.3 | Exactly one ldp:membershipResource triple | `c5_4_1_3`, `readConfig`, `readConfig_sound` | full | Checked at creation and on PUT / PATCH (`containerWf`). |
| 5.4.1.4 | Exactly one hasMemberRelation or isMemberOfRelation triple | `c5_4_1_4`, `readConfig`, `readConfig_sound` | full |  |
| 5.4.1.4.1 | Pattern 1: exactly one hasMemberRelation = membership predicate | `c5_4_1_4_1`, `readConfig_sound` | full |  |
| 5.4.1.4.2 | Pattern 2: exactly one isMemberOfRelation = membership predicate | `c5_4_1_4_2`, `readConfig_sound` | full |  |
| 5.4.1.5 | DC behaves as if it had insertedContentRelation MemberSubject | `c5_4_1_5`, `finishCfg`, `memberDerived_subject`, `direct_cfg_icr` | full | A DC graph may contain only that value. |
| 5.4.2.1 | POST updates the membership triples, consistent with exposed predicates | `c5_4_2_1`, `serve_c5_4_2_1`, `Config.shape_triple`, `config_change_stale` | full | Proved for the triple added by the POST; earlier membership triples after a change of configuration keep their old shape (Observation 8). |
| 5.4.2.1 | Membership triples MAY be modified by other means | `Res.members` | omitted | No operation other than POST / DELETE touches them. |
| 5.4.3.1 | Delete of a created member removes the membership triple | `c5_4_3_1`, `serve_c5_4_3_1`, `deleteUpd` | full | Stated for both membership patterns (the text says "object of a membership triple", Observation 11); also done for Indirect Containers (allowed by the note of 5.2.5.1). |
| 5.5.1.1 | IC MUST be a conforming DC | `c5_x_1_1`, `LdpClass.parent`, `hierarchy_indirect_differs` | full | The vocabulary file and the Terminology section disagree (Observation 1). |
| 5.5.1.2 | IC: exactly one insertedContentRelation; member-derived URI is the object of the triple with predicate ICR | `c5_5_1_2`, `memberDerived`, `readConfig_sound`, `icr_several_refused` | full | More than one (or no) such triple: the creation is refused with 400, a choice where the document leaves it open (Observation 7). Only the triples of the entity are searched, whatever their subject. |
| 5.5.2.1 | IC with ICR other than MemberSubject adds contains triple | `c5_5_2_1`, `serve_c5_5_2_1`, `ex16_contains_not_member` | full |  |
| 6.1.1 | Membership not exclusive | `membership_not_exclusive` | full | Non-normative; checked. |
| 6.1.2 | Servers should not re-use URIs | `c5_2_3_11` | full | Non-normative. |
| 6.2.1 to 6.2.6 | Informative remarks on HTTP (extra formats, other update methods, 404 after DELETE, effects on other resources, PATCH formats, inferring content type) | `delete_then_404` | simplified | Non-normative; 6.2.3 proved, others no formal content. |
| 6.3.1 to 6.3.3 | Informative remarks on RDF (subjects, extra triples about members, several types) | `Parts.memberInfo`, `Parts.contentInfo`, `multiple_types` | simplified | Non-normative; 6.3.2 as the policy `inlineMembers`. |
| 7.1.1 | Accept-Post syntax (# media-range) | `Resp.acceptPost` | simplified | A list of media types; no wildcard ranges or parameters, no textual syntax. |
| 7.1.2 | Accept-Post SHOULD appear on OPTIONS; presence implies POST allowed | `c7_1_2`, `serve_c7_1_2` | full | Iff. |
| 7.1.3 | IANA registration | - | omitted | Registration template; no formal content. |
| 7.2.1 | Prefer return=representation: summary | `Hints` | full |  |
| 7.2.2.1 | include parameter and `ldp-uri-list` ABNF | `parseParam`, `parseUriList`, `prefer_grammar`, `ex17_parse` | parameter | The ABNF is implemented; `URI` of RFC 3986 is the parameter `uriOk` (default `simpleUri`). |
| 7.2.2.2 | omit parameter | `parseParam`, `ex22_parse` | parameter | As above. |
| 7.2.2.3 | Conflicting hints: no requirement | `select`, `prefer_conflict_and_unknown` | full | Choice: treated as no hints. |
| 7.2.2.4 | Defined URIs: containment, membership, minimal-container (and PreferEmptyContainer) | `Portion`, `Portion.ofIri`, `prefer_portions` | full |  |
| 7.2.3 | Examples 19 to 25 | `ex19_full`, `ex21_minimal`, `ex23_omit`, `ex25_membership` | full | Under the policy `inlineMembers`. |
| 8.1 | describedby link relation registration | `Link.rel = "describedby"` | omitted | IANA registration text; the relation name is used in 5.2.3.12 and 5.2.8.1. |
| 9 | Security considerations (non-normative) | - | omitted |  |
| A to C | Acknowledgements, change history, references | - | omitted |  |
| Vocabulary | Ontology header (title, description, label, comment, created, prefix) | `ontologyHeader` | simplified | Creators, publisher, `rdfs:seeAlso` links are not transcribed. |
| Vocabulary | 29 terms (classes, properties, individuals) with label, comment, status, subClassOf, domain, range, equivalent, seeAlso, isDefinedBy | `vocabulary`, `vocabulary_length` | full | Generated mechanically from the Turtle file. |
| Vocabulary | Comparison with the document | `documentTerms_defined`, `vocabularyOnly_length`, `kinds_of_document_terms`, `hierarchy_agrees_except_indirect`, `hierarchy_indirect_differs`, `figure_edges`, `stable_terms_cover_document`, `prefer_empty_archaic`, `prefer_portions`, `property_domains` | full | Fig. 2 and Fig. 3 are images; `figure_edges` encodes the edges as the surrounding prose describes them, not read from the images. Differences: Observations 1 to 4. |

## Validation

All checks below are theorems proved by `decide +kernel` on the executable server `serve` (files `Examples`, `Examples2`) or by `decide` on the vocabulary data (`Ontology`). Relative IRIs of the document's Turtle are written as the absolute IRIs they resolve to; literals are lexical forms.

- Examples 1 and 2 (Basic Container): `ex2_get` (status, body as a set of triples, `Content-Type`, the two type links, `Accept-Post`, `Allow: GET,HEAD,OPTIONS,POST,PUT`), `ex1_containment`; POST and DELETE round trip on it: `ex1_post`, `ex1_post_delete`.
- Examples 3 to 6 (net worth resource, an LDP-RS whose `o:asset` / `o:liability` triples are the membership triples of two Direct Containers): `ex4_nw` (body, `Allow: GET,HEAD,OPTIONS,PUT,DELETE`, type links, no `Accept-Post`).
- Examples 7 to 10: `ex8_assets`, `ex10_liabs` (headers as shown; bodies under an omit-membership hint, see Observation 5), `ex8_unhinted_differs`.
- Examples 11 and 12 (POST of a liability): `ex12_post_liability` (201, `Location`, type links, the membership triple in the net worth resource and the containment triple, "at least two new triples"), `ex12_post_delete`.
- Examples 13 to 16 (Indirect Container, `Slug: george`, `foaf:primaryTopic <#me>`): `ex14_advisors`, `ex16_post_advisor` (`Location: .../advisors/george`, `nw o:advisor george#me`, `advisors ldp:contains george`), `ex16_post_delete`, `ex16_contains_not_member` (5.5.2.1), `ex16_links_differ` (Observation 9).
- Examples 17 and 18 (minimal container via `Prefer`): `ex17_parse` (the header value parsed by the 7.2.2.1 grammar), `ex18_minimal` (body, `Preference-Applied`, type links, `Accept-Post`, `Allow`).
- Examples 19 to 25 (Prefer include / omit): `ex19_full` (with the optional 6.3.2 triples), `ex21_minimal`, `ex22_parse`, `ex23_omit`, `ex24_parse`, `ex25_membership`; grammar corner cases `prefer_grammar`; conflicting and unknown hints `prefer_conflict_and_unknown`.
- Clauses without an example in the document: content negotiation `negotiation_cases` (ten `Accept` headers, including ties, wildcards, q=0); PUT `put_roundtrip`, `put_replaces`, `put_containment_refused`, `put_ifmatch` (412, 428, 409 before 412), `put_unacceptable`, `put_no_create`; PATCH `patch_cases`; OPTIONS headers `options_headers`; `constrainedBy` link `constrained_by`; LDP-NR creation with an associated LDP-RS `nr_post`, `nr_get_options`, `nr_delete`, `nr_unsupported`; interaction models `create_container`, `server_statement_wins`, `unhonourable_models`, `create_direct_container`, `default_models`; URI re-use `no_reuse`; types `multiple_types`, `types_change`; 6.1.1 `membership_not_exclusive`; Observations 7 and 8 `icr_several_refused`, `config_change_stale`.
- Vocabulary file against the document: `vocabulary_length` (29 terms), `documentTerms_defined`, `vocabularyOnly_length`, `kinds_of_document_terms`, `hierarchy_agrees_except_indirect`, `hierarchy_indirect_differs`, `figure_edges`, `stable_terms_cover_document`, `prefer_empty_archaic`, `prefer_portions`, `property_domains`.
- General theorems (all requests, states, policies): `serve_conforms` bundles `serve_c4_2_1_3` ... `serve_c7_1_2`; further `serve_c4_2_6_1` (HEAD equals GET without entity), `delete_then_404` (6.2.3), `readConfig_sound` (5.4.1.3, 5.4.1.4, 5.4.1.4.1, 5.4.1.4.2, 5.4.1.5, 5.5.1.2 for every accepted container configuration), `resolveModel_honours`, the table of 5.1 (`table_basic_create`, `table_direct_create`, `table_indirect_create`, `table_delete_ldpc`), the Section 2 term lemmas (`stored_split`, `containment_minimal_disjoint`, `membership_patterns`), `holds_c4_3_1_1`, `holds_c4_4_1_1`, `holds_c5_2_1_1`, `holds_c5_x_1_1`, `holds_c5_4_1_5`.
- Official test suite: the LDP test suite (linked from the Recommendation) is a harness that runs against a live server; no case of it was transcribed.

## Stated claims not proved

- 5.2.3.4 note: "LDP assumes that the interaction model of a resource is fixed when the resource is created". No operation of `serve` writes the `model` field of an existing resource, but no theorem states that the model is preserved by every request.
- 5.5.1.2: "indirect container member creation is only well-defined by LDP when the document supplied by the client ... has an RDF media type". In the model a non-RDF creation in an Indirect Container whose relation is not `ldp:MemberSubject` is refused (no member-derived URI); this is not stated as a theorem.
- 4.2.4.3 note: PUT requests in a GET / update / PUT sequence "are intended to work as long as the LDP-server-managed properties are identical". Checked on one container (`put_roundtrip`), not proved in general (it also depends on the parameter `Policy.acceptable`).
- 7.1.2: "The presence of a specific document format in this header indicates that that specific format is allowed on POST requests". Proved for the RDF media types (`planPost_not415`, `serve_c5_2_3_5`, `serve_c5_2_3_14`); for the non-RDF types of `Policy.acceptNr` only checked on an example (`nr_post`).
- 5.2.1.5 (SHOULD respect all hints): proved only for `include` of the minimal-container portion (`serve_c5_2_1_5`); `omit`, combined `include` and the 7.2.2.4 portions are checked on Examples 17 to 25.
- 4.2.4.2 and 5.2.3.9 (SHOULD allow updates / creation without detailed knowledge of server constraints): no formal content; not proved.

## Observations

Each was checked against the saved text; none is in an earlier audit (there is none for LDP).

1. Place of the Indirect Container in the class hierarchy. 5.5.1.1: "Each LDP Indirect Container MUST also be a conforming LDP Direct Container". The vocabulary file: `:IndirectContainer a rdfs:Class; rdfs:subClassOf :Container`, with no link to `:DirectContainer`; the Terminology section only says "An LDPC similar to a LDP-DC", and 5.5.1.1 itself lets clients infer only `rdf:type ldp:Container`. Choice: the normative clause (`LdpClass.parent .indirect = some .direct`); the difference is `hierarchy_indirect_differs`. Possible specification defect (vocabulary and normative text disagree).
2. The `rdfs:comment`s of the two container classes in the vocabulary are swapped. `:DirectContainer` has "An LDPC that is similar to a LDP-DC but it allows an indirection with the ability to list as member a resource, such as a URI representing a real-world object, that is different from the resource that is created." (a description of the Indirect Container), and `:IndirectContainer` has "An LDPC that has the flexibility of choosing what form the membership triples take." (the Terminology section's description of the Direct Container: "allowing the flexibility of choosing what form its membership triples take"). The data in `Ontology.vocabulary` transcribe the file as it is. Possible specification defect (vocabulary, editorial).
3. `ldp:PreferEmptyContainer`. 7.2.2.4: "http://www.w3.org/ns/ldp#PreferMinimalContainer or the equivalent but deprecated term http://www.w3.org/ns/ldp#PreferEmptyContainer". The vocabulary: `rdfs:comment "Archaic alias for ldp:PreferMinimalContainer"; vs:term_status "archaic"; owl:equivalentProperty :PreferMinimalContainer`, while both terms are declared `owl:Individual`, so the equivalence is stated with a property axiom between individuals. Choice: both IRIs name the minimal-container portion (`Portion.ofIri`, `prefer_empty_archaic`). Minor; the `owl:equivalentProperty` between individuals is a modelling error in the vocabulary.
4. Label typo in the vocabulary: `:isMemberOfRelation ... rdfs:label "isMemmberOfRelation"`. Transcribed as is. Editorial defect.
5. Membership triples in an unhinted container representation. Example 8 (a GET of `/netWorth/nw1/assets/` with no `Prefer` header) shows only the container's own triples and `ldp:contains <a1>, <a2>`, no `o:asset` triples; Example 19 ("the following is the representation of http://example.org/netWorth/nw1/assets/") and Example 25 (with `include="...PreferMembership ..."`) show `<http://example.org/netWorth/nw1/> a o:NetWorth; o:asset <a1>, <a3>, <a2>`; and 4.3.1.10 says "all content defined by LDP must be explicitly represented". The definition of minimal-container triples hedges: "minus its membership triples (if either are considered part of its state)". Choice: the unhinted representation contains the membership triples; Examples 8 and 10 are checked under an omit-membership hint (`ex8_assets`, `ex8_unhinted_differs`). Ambiguity; the examples are inconsistent with each other.
6. No default interaction model. 5.2.3.4: "If the request header specifies a LDPR interaction model ... If the request header specifies a LDPC interaction model ... This specification does not constrain the server's behavior in other cases." Choice: with no `Link: rel="type"` header, an RDF entity creates an LDP-RS and a non-RDF entity an LDP-NR (`resolveModel`, `default_models`); the clause predicate `c5_2_3_4''` only constrains requests that name at least one class. Gap, deliberate in the text.
7. Several (or no) `ldp:insertedContentRelation` triples in the client's input. 5.5.1.2: "The member-derived-URI is taken from some triple ( S, P, O ) in the document supplied by the client ... LDP does not define the behavior when more than one triple containing the predicate P is present in the client's input." The case of no such triple is not mentioned either, and S is unconstrained. Choice: exactly one triple with predicate P (any subject) gives the URI; otherwise the creation is refused with 400 (`memberDerived`, `memberBad`, `icr_several_refused`). Gap.
8. Membership triples after a change of configuration. 5.4.2.1: "the resulting membership triple MUST be consistent with any LDP-defined predicates it exposes. A LDP Direct Container's membership triples MAY also be modified via through other means." Nothing says what happens to existing membership triples when `ldp:hasMemberRelation` or `ldp:membershipResource` is changed (5.2.7.1 recommends PATCH for exactly these minimal-container triples). Choice: existing membership triples are kept unchanged (`config_change_stale`: after the PATCH the old `o:liability` triples remain while the container exposes `o:asset`). Gap; also the typo "via through".
9. Example 16 against 5.2.1.4. 5.2.1.4: servers "MUST advertise their LDP support by exposing a HTTP Link header with a target URI matching the type of container ... in all responses to requests made to the LDPC's HTTP Request-URI". Example 16, the response to the POST to the advisors Indirect Container, has `Link: <http://www.w3.org/ns/ldp#RDFSource>; rel="type", <http://www.w3.org/ns/ldp#Resource>; rel="type"`, while Example 12, the analogous POST to a Direct Container, has `ldp:DirectContainer`. Choice: the clause (`ex16_links_differ`). Possible specification defect (example contradicts a MUST).
10. Example 14 against Examples 4 and 6. Examples 4 and 6 serve `http://example.org/netWorth/nw1/` as an LDP-RS (`Link: <...#RDFSource>`, body with the `o:asset` and `o:liability` triples). Example 14, a GET of the same URI, has `Link: <http://www.w3.org/ns/ldp#DirectContainer>; rel="type"` but `Allow: GET,OPTIONS,HEAD,PUT,DELETE` (no POST, no `Accept-Post`), and a body without the asset and liability triples that also contains the advisors container's triples (`<advisors/> a ldp:IndirectContainer; ... ldp:membershipResource <>`). Choice: the net worth resource stays an LDP-RS with all its membership triples (`ex4_nw`), and the advisors container is checked as its own resource (`ex14_advisors`). Possible specification defect (inconsistent examples).
11. Scope of 5.4.3.1. "When a LDPR identified by the object of a membership triple which was originally created by the LDP-DC is deleted, the LDPC server MUST also remove the corresponding membership triple." With the pattern ( member-derived-URI , membership-predicate , membership-constant-URI ) of 5.4.1.4.2 the member is the subject, so the literal text does not cover containers that use `ldp:isMemberOfRelation`. Choice: both patterns (`c5_4_3_1` uses `Config.triple`). Possible specification defect (incomplete clause).
12. 4.2.4.5: "LDP servers MUST respond with status code 412 (Condition Failed)". RFC 7232, which the clause cites, names 412 "Precondition Failed". The status number is what the model uses. Editorial defect.
13. Section 3 lists the status of the sections as "... 7. HTTP Header Definitions: normative 8. Security Considerations: non-normative ...", but in the document section 8 is "Link Relations" (the `describedby` registration) and Security Considerations is section 9; the status of section 8 is not given. Not modelled (section 8 has no formal content). Editorial defect.
14. Section 2, Membership triples: "Each linked container exposes properties (see section 5.2.1 General) that allow clients to determine which pattern it uses"; those properties (`ldp:membershipResource`, `ldp:hasMemberRelation`, `ldp:isMemberOfRelation`, `ldp:insertedContentRelation`) are defined in 5.4.1 and 5.5.1, not 5.2.1. Editorial (wrong cross-reference).
15. HEAD. 4.2.6: "HTTP generally requires that HEAD responses include the same headers as GET responses"; 5.2.6: "HTTP recommends that HEAD responses include the same headers as GET responses". Choice: equality of headers (`c4_2_6_1`, proved). Minor inconsistency of wording.
16. Scope of `constrainedBy` (4.2.1.6): the obligation is for "all responses to requests that fail due to violation of those constraints", and the text gives as example "a server that refuses resource creation requests via HTTP PUT, POST, or PATCH would return this Link header on its 4xx responses". Which failures are "due to violation of those constraints" is not decidable from a response. Choice: every 4xx answer to POST, PUT and PATCH carries the link (stronger than required; "The same Link header MAY be provided on other responses"). Modelling note, not a defect.
