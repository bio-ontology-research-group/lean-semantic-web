# Web Access Control (with the ACL ontology) and the Solid Protocol: Lean translation coverage

## Documents

- Web Access Control, Version 1.0.0, W3C Solid Community Group, **Draft Community Group Report, 12 May 2024** (not a W3C Standard, not on the W3C Standards Track). This version: https://solidproject.org/TR/2024/wac-20240512; fetched from https://solidproject.org/TR/wac. Saved: `$DATA/semweb-audit-scratch/full/solid-wac/src/wac.html` (text copy `wac.txt`). Main document, covered first.
- ACL ontology, http://www.w3.org/ns/auth/acl, fetched with `Accept: text/turtle` ("Basic Access Control ontology", no date in the file). Saved: `.../src/acl.ttl`.
- Solid Protocol, Version 0.11.0, W3C Solid Community Group, **Draft Community Group Report, 12 May 2024**. Fetched from https://solidproject.org/TR/protocol. Saved: `.../src/protocol.html` (text copy `protocol.txt`). Secondary document.
- No errata pages exist for these reports.
- Lean files: `LeanSemanticWeb/Specs/SolidWac.lean` (umbrella) and `LeanSemanticWeb/Specs/SolidWac/{Rdf,Wac,WacAllow,N3Patch,Server,Clauses,Proofs,Proofs2,Proofs3,Proofs4,Examples}.lean`, namespace `LeanSemanticWeb.Specs.SolidWac`. The module imports no other `LeanSemanticWeb` module (RDF terms and graphs and the HTTP record model are local; nothing copied). There is no earlier fragment module or audit report for WAC or Solid, so every observation is new.

## Summary

- Inventory: 200 items (157 full, 2 simplified, 15 parameter, 0 omitted, 26 informative). WAC: 80 rows; ACL ontology: 23 rows (every class and property one row); Solid Protocol: 97 rows (one row per marked requirement, grouped where several identical-status requirements share one sentence). Informative rows are non-normative text, client freedoms ("can", MAY) and definitions of terms; the two simplified rows are the Note "Container Permissions" (recursive deletion is not offered) and the contained resource metadata (counters for sizes and times).
- Lean: 3758 lines in 12 files; 174 theorems (no `example` declarations), of which 56 are `decide +kernel` checks on the executable model (worked examples, ontology data, the N3 Patch example, the WAC-Allow grammar, the reference server on a small storage) and the rest are proofs. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`. Checked with `#print axioms` (scratch file): main theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (`effAcl_fuel_enough` on `propext`, `Quot.sound`).
- Organisation: WAC itself (Effective ACL Resource Algorithm, Authorization Conformance, evaluation with origins, access modes, WAC-Allow) is a set of executable definitions in `Wac`, `WacAllow`; the Solid Protocol is translated as clause predicates over server transitions (`Clauses`) plus one executable reference server (`Server`) that enforces WAC; `Proofs*` show the reference server meets the clauses marked "Proved" below. Central result: `serve_2xx_authorized` / `core_change_authorized` (every 2xx answer and every change of state follows a successful WAC evaluation), with `serve_wac_server_read/create/update/delete/control_operation` showing the requirements evaluated include the normative ones of WAC 5.3.1.
- The three most important limits, in plain words: (1) HTTP, TLS, authentication, content parsing (Turtle, JSON-LD, N3), group-document dereferencing, notifications and LDN are parameters or outside the model; requests and responses are records of the fields the clauses mention. (2) Some server clauses are proved only on examples (trailing-slash uniqueness and the root ACL Control invariant are not proved to be preserved by every request; POST URI assignment, intermediate containers, 405 for unsupported methods are checked on examples), and the PATCH forms of the protected-triples clauses are implemented but not proved. (3) Where the texts leave choices open or disagree (inherited `acl:accessTo`, the target of the create requirement, origin and agent in one or two Authorizations, the WAC-Allow grammar against its error handling, blank nodes in N3 Patch insertions) one documented reading is taken (Observations).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| WAC 1.1 | Term "URI", "resource" | `Uri`, `Uri.str`, `Uri.wf` | simplified | A record (origin, path segments, trailing slash, auxiliary tag): the URI is given in parsed form; RFC 3986 parsing and resolution are the delegated part and are not modelled. Status simplified: the delegated part is a fixed record, not an explicit argument. |
| WAC 1.1 | Term "container resource", "root container" | `AclStore.container`, `Uri.parent`, `Uri.root`, `Uri.isContainer` | full | WAC leaves the hierarchy abstract: a field of `AclStore`; instantiated with the slash hierarchy of Solid 3.1. |
| WAC 1.1 | Term "ACL resource" | `AclStore.aclOf`, `AclStore.aclDoc`, `Graph` | full |  |
| WAC 1.1 | Term "Authorization" | `Authz`, `describe` | full |  |
| WAC 1.1 | Term "access mode" | `Mode` | full |  |
| WAC 1.1 | Terms "agent", "agent group", "agent class" | `Ctx.agent`, `groupMember`, `Authz.matchesAgent` | full |  |
| WAC 1.1 | Term "origin" | `Ctx.origin` | full |  |
| WAC 1.2 | Prefixes rdf, acl, foaf, vcard | `rdfNs`, `aclNs`, `foafNs`, `vcardNs` | full |  |
| WAC 1.3 | Conformance key words; non-normative parts | - | informative | No formal content. |
| WAC 2 | HTTP Interactions (non-normative) | - | informative | Non-normative section. |
| WAC 3.1 | #server-link-acl: Link rel=acl to the associated ACL resource | `wac_server_link_acl`, `serve_wac_server_link_acl` | full | Proved for the reference server (in-scope requests to subject resources). |
| WAC 3.1 | #server-resource-acl-max: at most one ACL resource per resource | `AtMostOneAcl`, `aclOf_at_most_one`, `wac_server_resource_acl_max`, `serve_wac_server_resource_acl_max` | full | Function form of the association, and at most one `acl` link per response (proved). |
| WAC 3.1 | #client-link-acl: clients discover the ACL resource from the Link header | `clientDiscoverAcl`, `client_discovers_acl` | full | Client side as a function on responses. |
| WAC 3.1 | #client-acl-uri: clients MUST NOT derive the ACL URI by string operations | `wac_client_acl_uri`, `linkClient`, `linkClient_acl_uri` | full | A client is a function from the resource URI and the response to the ACL URI it uses; the requirement is that the result does not depend on the resource URI. The link-following client `clientDiscoverAcl` satisfies it. |
| WAC 3.1 | Notes "ACL Resource URI Security", "URI Origin" | - | informative | Non-normative; the reference server keeps ACL resources on the subject's origin. |
| WAC 3.2 | ACL resource is an RDF document holding Authorizations | `AclStore.aclDoc`, `authorizations` | full |  |
| WAC 3.2 | #server-get-acl-turtle | `wac_server_get_acl_turtle`, `serve_wac_server_get_acl_turtle` | full | Proved (neither 405 nor 406) for in-scope requests. |
| WAC 3.2 | #server-acl-without-representation (inheritance needs no representation) | `InheritNoRep`, `wac_server_acl_without_representation_holds` | full |  |
| WAC 3.2 | #server-get-acl-without-representation: 404 | `wac_server_get_acl_without_representation`, `serve_wac_server_get_acl_without_representation` | full | Proved. |
| WAC 3.2 | #server-root-container-acl: representation of the root ACL resource | `wac_server_root_container_acl`, `serve_wac_server_root_container_acl` | full | Proved under the invariant of the next row and `Accept` absent. |
| WAC 3.2 | #server-root-container-acl-authorization-control | `RootAclHasControl`, `wac_server_root_container_acl_authorization_control` | full | State predicate. The reference server refuses (409) writes that would remove it and never deletes the root ACL (`srv_root_acl_keep`, `srv_delete_protect`); preservation by every request is NOT proved. |
| WAC 4 | Authorization: instance of acl:Authorization described by RDF statements | `Authz`, `describe`, `authorizations` | full |  |
| WAC 4.1 | acl:accessTo | `Authz.accessTo`, `evalAuths` | full |  |
| WAC 4.1 | acl:default | `Authz.default`, `evalAuths` | full | Applies to resources whose effective ACL resource is the container's (Observation 3). |
| WAC 4.2 | acl:mode and the four modes Read, Write, Append, Control | `Mode`, `Mode.iri`, `Authz.allowedModes` | full |  |
| WAC 4.2 | Note: acl:Access superclass not used for matching; Append subclass of Write | `Mode.ofIri`, `append_sub_write`, `modes_sub_access` | full |  |
| WAC 4.2 | Notes "URI Ownership", "Loss of Control Mitigation" | - | informative | Non-normative. |
| WAC 4.3 | acl:agent | `Authz.matchesAgent` | full |  |
| WAC 4.3 | acl:agentClass with foaf:Agent and acl:AuthenticatedAgent | `Authz.matchesAgent` | full | Other agent classes match nobody. |
| WAC 4.3 | acl:agentGroup, members by vcard:hasMember | `groupMember`, `Env.groupDoc` | parameter | Dereferencing the group is the parameter `Env.groupDoc`; the membership test itself is literal. |
| WAC 4.3 | acl:origin | `Authz.matchesOrigin` | full |  |
| WAC 5 | Servers evaluate the Authorizations of referenced resources | `authorized`, `core` | full |  |
| WAC 5.1 | Effective ACL Resource Algorithm (steps 1-4) | `effAclAux`, `effAclAnchor`, `effAcl_own`, `effAcl_inherit` | full | Bounded loop (fuel depth + 1); `effAcl_fuel_enough` proves the fuel suffices when the root has an ACL representation. |
| WAC 5.1 | "Returns string (the URI of an ACL Resource)" | `effectiveAcl` | full |  |
| WAC 5.1 | Note "Effective ACL Resource Alternatives" | - | informative | Non-normative. |
| WAC 5.2 | Authorization Conformance (four bullets) | `Authz.applicable` | full | Checked by `not_applicable`. |
| WAC 5.3 | Evaluation stops when all requests granted; non-matching Authorizations have no effect; else denied | `needGranted`, `authorized` | full |  |
| WAC 5.3 | Explicit (accessTo) or inherited (default) evaluation | `evalAuths` | full | Observation 3 on the reading. |
| WAC 5.3 | Mode that is a limitation of another: either mode grants | `Mode.implies`, `Mode.implies_table`, `granted_write_appendWrite` | full |  |
| WAC 5.3 | acl:origin only considered with an Origin header | `modeGranted` | full |  |
| WAC 5.3.1 | General description of read / write / append / control operations | `Op` | informative | Opening description ("Generally: ...") of the operations; the requirements follow in the next rows and are translated by `Op`. |
| WAC 5.3.1 | #server-read-operation | `opNeeds`, `wac_server_read_operation`, `serve_wac_server_read_operation` | full | Proved. |
| WAC 5.3.1 | #server-create-operation | `wac_server_create_operation`, `wac_server_create_operation_post`, proofs of the same names | full | Proved for PUT/PATCH (target and intermediate containers) and POST. |
| WAC 5.3.1 | #server-update-operation | `wac_server_update_operation`, `serve_wac_server_update_operation` | full | Proved. |
| WAC 5.3.1 | #server-delete-operation | `wac_server_delete_operation`, `serve_wac_server_delete_operation` | full | Proved. |
| WAC 5.3.1 | #server-control-operation | `wac_server_control_operation`, `serve_wac_server_control_operation` | full | Proved (any method but OPTIONS). |
| WAC 5.3.1 | Note "Container Permissions" | `newResources`, `reqNeeds` | simplified | Intermediate containers get the create requirements (`newResources`, `reqNeeds`); recursive container deletion is not offered by the reference server (409), so the second paragraph has no object. |
| WAC 5.3.1 | Note "Reinstated Resource Permissions" | `St.del` | informative | Non-normative; the reference server deletes the ACL resource with its subject. |
| WAC 5.3.1 | Note table: ACL resource target needs Control only | `methodNeeds`, `reqNeeds` | full | OPTIONS needs nothing (choice). |
| WAC 5.3.1 | Note table: GET needs Read | `methodNeeds` | full | HEAD read like GET. |
| WAC 5.3.1 | Note table: POST needs Append or Write | `methodNeeds` | full | Target of the POST; the normative create requirement on the new member is added (Observation 4). |
| WAC 5.3.1 | Note table: PUT create / replace | `methodNeeds` | full |  |
| WAC 5.3.1 | Note table: PATCH insert / delete / create | `methodNeeds` | full |  |
| WAC 5.3.1 | Note table: DELETE needs Write | `methodNeeds` | full |  |
| WAC 5.3.2 | Web Origin Authorization (three bullets) | `modeGranted`, `origin_cases`, `origin_not_alone` | full | Per required mode; agent and origin may be matched by different Authorizations (Observation 6). |
| WAC 5.3.2 | #server-cors-acao-acah | `wac_server_cors_acao_acah`, `serve_wac_server_cors_acao_acah` | full | Proved. |
| WAC 5.3.2 | Notes "Rejection Reason", "Trusted Origins" | `Env.trustedOrigin` | parameter | Trusted origins are a parameter; rejection reasons are not modelled. |
| WAC 5.3.3 | ASK query 1 (accessTo, agent, mode) | `ask1` | full | Non-normative; checked against the evaluator. |
| WAC 5.3.3 | ASK query 2 (default, agentClass, subClassOf+) | `Authz.askModeMatch`, `ask2`, `access_mode_value` | full | Differs from the evaluator for acl:Access values (Observation 2). |
| WAC 5.3.3 | ASK query 3 (agentGroup, vcard:hasMember) | `ask3` | full |  |
| WAC 5.3.4 | #server-wac-allow | `wac_server_wac_allow`, `serve_wac_server_wac_allow` | full | Proved. |
| WAC 5.3.4 | #client-wac-allow | `clientPrivileges` | full |  |
| WAC 5.3.4 | #server-cors-aceh-wac-allow | `wac_server_cors_aceh_wac_allow`, `serve_wac_server_cors_aceh_wac_allow` | full | Proved. |
| WAC 6.1 | ABNF `wac-allow` (header line) | `wacAllowP` | simplified | The field value is translated (`wacAllowP`); the header-name framing and field syntax of the line are HTTP's (RFC 9110) and are the delegated part. Status simplified: the delegated part is not an explicit argument. |
| WAC 6.1 | ABNF `access-param` | `accessParamP` | full |  |
| WAC 6.1 | ABNF `permission-group = 1*ALPHA` | `accessParamP` | full |  |
| WAC 6.1 | ABNF `access-modes` | `accessModesP` | full |  |
| WAC 6.1 | ABNF `access-mode` (four case-insensitive literals) | `accessModeOf`, `wacAllow_case` | full |  |
| WAC 6.1 | Field value is a comma-separated list; modes whitespace-separated | `splitOn`, `tokens`, `wacAllow_ows` | full | RFC 9110 recipient list rule. |
| WAC 6.1 | Permission groups `user`, `public` | `PermGroup`, `grantedModes`, `renderWacAllow` | full |  |
| WAC 6.1 | access-mode corresponds to the ontology's modes | `accessModeOf`, `Mode` | full |  |
| WAC 6.1 | #client-wac-allow-parsing (error handling, ignore non-matching, skip unrecognised) | `clientWacAllow`, `wacAllow_bad`, `wacAllow_unrecognised` | full | Relaxed pattern for modes (Observation 5). |
| WAC 6.2 | `acl` link relation registration | `aclLinkRelation` | full |  |
| WAC 7 | Extensions MUST NOT contradict WAC | - | omitted | No formal content. Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| WAC 7.1 | Authorization Extensions, acl:accessToClass (non-normative) | `Authz.accessToClass` | informative | Non-normative extension; the property is read from the graph (`Authz.accessToClass`) but the text states no requirement. |
| WAC 7.2 | Unrecognised modes MUST NOT stop processing; continue as if absent | `unrecognised_modes_ignored` | full | Proved. |
| WAC 7.2 | Foreign-namespaced modes MUST NOT cause increased access | `foreign_modes_no_increase`, `foreign_mode` | full | Proved. |
| WAC 7.3 | Permission Inheritance Extensions (non-normative) | - | informative | Non-normative. |
| WAC 7.4 | Distinct Effective ACL Resource Extensions (non-normative) | - | informative | Non-normative. |
| WAC 8 | Considerations, review questionnaire | - | informative | Non-normative. |
| ACL ontology | Class acl:Access | `aclClasses` | full |  |
| ACL ontology | Class acl:Append (subClassOf Access, Write) | `aclClasses` | full |  |
| ACL ontology | Class acl:AuthenticatedAgent (subClassOf foaf:Agent) | `aclClasses` | full |  |
| ACL ontology | Class acl:Authorization | `aclClasses` | full |  |
| ACL ontology | Class acl:Control (subClassOf Access) | `aclClasses` | full |  |
| ACL ontology | Class acl:Origin (seeAlso) | `aclClasses` | full |  |
| ACL ontology | Class acl:Read (subClassOf Access) | `aclClasses` | full |  |
| ACL ontology | Class acl:Write (subClassOf Access) | `aclClasses` | full |  |
| ACL ontology | Property acl:accessControl (domain, range, subPropertyOf rdfs:seeAlso) | `aclProps` | full |  |
| ACL ontology | Property acl:accessTo | `aclProps` | full |  |
| ACL ontology | Property acl:accessToClass | `aclProps` | full |  |
| ACL ontology | Property acl:agent | `aclProps` | full |  |
| ACL ontology | Property acl:agentClass | `aclProps` | full |  |
| ACL ontology | Property acl:agentGroup | `aclProps` | full | Comment says vcard:member (Observation 1). |
| ACL ontology | Property acl:default | `aclProps` | full |  |
| ACL ontology | Property acl:defaultForNew (obsolete) | `aclProps` | full |  |
| ACL ontology | Property acl:delegates | `aclProps` | full | Not used by WAC. |
| ACL ontology | Property acl:mode | `aclProps` | full |  |
| ACL ontology | Property acl:origin | `aclProps` | full |  |
| ACL ontology | Property acl:owner | `aclProps` | full | Not used by WAC. |
| ACL ontology | Ontology header (foaf:topic, dct:title, rdfs:comment) | `aclHeader` | full |  |
| ACL ontology | rdfs:label language tags and rdfs:comment texts | `ClassDecl`, `PropDecl` | full | Labels exact with an `en` flag; comments are the exact texts of the Turtle file (including line breaks and indentation), also the ontology header comment. |
| ACL ontology | Graph of the ontology (93 statements) and subclass closure | `Ont.toGraph`, `aclOntology_graph_size`, `Ont.subClassOfPlus` | full |  |
| Solid 1.1 | Terms storage, owner, read / write / append operation, resource metadata | `St`, `St.owners`, `Op`, `St.metadata` | informative | Definitions of terms; they state no requirement (the requirements on storages and owners are separate rows). |
| Solid 1.2 | Prefixes ldp, solid, pim, dcterms, stat | `ldpNs` ... `statNs` | full | Observation 13 on `stat`. |
| Solid 1.3 | Conformance, classes of products, interoperability | - | informative | No formal content. |
| Solid 1.4 | Relationship to LDP (non-normative) | - | informative | Non-normative. |
| Solid 2.1 | #server-http, #server-caching, #server-http-11, #server-http-2 | `Req`, `Resp` | parameter | HTTP is a record model. |
| Solid 2.1 | #server-tls-https (SHOULD) | `Req.insecure` | parameter |  |
| Solid 2.1 | #server-tls-https-redirect | `sp_server_tls_https_redirect`, `serve_sp_server_tls_https_redirect` | full | Proved. |
| Solid 2.1 | #server-unauthenticated: 401 (or 404) | `sp_server_unauthenticated`, `serve_sp_server_unauthenticated` | full | Proved: an unauthenticated request is never answered 403. |
| Solid 2.1 | #server-content-type-includes | `sp_server_content_type_includes`, `serve_sp_server_content_type_includes` | full | Proved. |
| Solid 2.1 | #server-content-type-missing: 400 | `sp_server_content_type_missing`, `serve_sp_server_content_type_missing` | full | Proved. |
| Solid 2.2 | #client-http, #client-caching, #client-http-11, #client-http-2 | - | parameter |  |
| Solid 2.2 | #client-authentication-different-credentials (MAY) | - | informative | Client freedom (MAY); no obligation. |
| Solid 2.2 | #client-content-type-includes | `sp_client_content_type_includes` | full | Predicate on requests. |
| Solid 3.1 | Slash semantics: paths ending with / are containers | `Uri.isContainer`, `Uri.parent` | full |  |
| Solid 3.1 | #server-uri-trailing-slash-distinct | `sp_server_uri_trailing_slash_distinct` | full | State predicate; the server redirects to or refuses the twin (`srv_slash_redirect`); preservation not proved. |
| Solid 3.1 | #server-uri-redirect-differing (MAY 301) | `preStorage` | full | Except for POST (Observation 9). |
| Solid 3.1 | #server-authorization-redirect | `sp_server_authorization_redirect`, `serve_sp_server_authorization_redirect` | full | Proved. |
| Solid 3.2 | URI Persistence (non-normative) | - | informative | Non-normative. |
| Solid 4.1 | #server-storage | `sp_server_storage`, `serve_preserves_storage` | full | Preservation proved. |
| Solid 4.1 | #server-storage-nonoverlapping | `sp_server_storage_nonoverlapping`, `sp_server_storage_nonoverlapping_space`, `nonoverlapping_space`, `serve_preserves_nonoverlapping`, `serve_preserves_nonoverlapping_space` | full | No URI is in the URI space (origin and path prefix) of two different storages (`sp_server_storage_nonoverlapping_space`); the reference server's storages are origin roots with distinct origins (`sp_server_storage_nonoverlapping`), which implies it; both are preserved by every request. |
| Solid 4.1 | #server-link-storage | `sp_server_link_storage`, `serve_sp_server_link_storage` | full | Proved. |
| Solid 4.1 | #client-link-storage, #client-storage-discovery, #client-rdf-storage ("can") | - | informative | "can": permission, no obligation. |
| Solid 4.1 | #server-storage-description (Link) | `sp_server_storage_description`, `serve_sp_server_storage_description` | full | Proved. |
| Solid 4.1 | #server-storage-description-resource (statements, rdf:type pim:Storage) | `Policy.storageDescription` | parameter | The description resource's content is not served by the model. |
| Solid 4.1 | #server-storage-track-owner | `sp_server_storage_track_owner`, `serve_preserves_track_owner` | full |  |
| Solid 4.1 | #server-storage-link-owner | `sp_server_storage_link_owner`, `serve_sp_server_storage_link_owner` | full | Proved. |
| Solid 4.2 | 1-1 correspondence of containment triples and path hierarchy | `St.containment`, `sp_containment_correspondence_holds` | full | Derived, never stored. |
| Solid 4.2 | #server-basic-container | `sp_server_basic_container`, `sp_server_basic_container_ldp`, `serve_sp_server_basic_container` | parameter | Behaviour of an LDP Basic Container is delegated to LDP and is the argument `ldp` of `sp_server_basic_container_ldp`; the type link is translated and proved for the reference server. |
| Solid 4.2 | Last-Modified from containment ("can") | - | informative | "can": permission, no obligation. |
| Solid 4.2.1 | #server-contained-resource-metadata (SHOULD) and its four properties | `St.metadata`, `srv_container_repr` | simplified | Size counted in triples / characters, times as counters. |
| Solid 4.3 | #server-auxiliary-resources-management | `sp_server_auxiliary_resources_management`, `serve_sp_server_auxiliary_resources_management` | full | Proved. |
| Solid 4.3 | Auxiliary resources are RDF documents; subject to 5 | `St.aux`, `actPut` | full | Non-RDF bodies to auxiliary resources get 415. |
| Solid 4.3 | #server-link-auxiliary-type | `sp_server_link_auxiliary_type`, `serve_sp_server_link_auxiliary_type` | full | Proved. |
| Solid 4.3 | #client-link-auxiliary-type ("can") | - | informative | "can": permission, no obligation. |
| Solid 4.3 | Auxiliary types table (acl, describedby) | `Aux`, `linksFor` | full |  |
| Solid 4.3.1 | Web Access Control auxiliary type | `Uri.acl` | full |  |
| Solid 4.3.2 | #server-description-resource-max | `Uri.descr` | full | Function. |
| Solid 4.3.2 | #server-description-resource-authorization | `sp_server_description_resource_authorization`, `serve_sp_server_description_resource_authorization` | full | Proved. |
| Solid 4.3.2 | #client-link-describes ("can") | `linksFor` | informative | "can" for clients: permission, no obligation; the server side (`describes` link) is translated in `linksFor`. |
| Solid 5 | #server-method-not-allowed: 405 | `sp_server_method_not_allowed`, `srv_post_file_405`, `srv_delete_protect` | full | Predicate; checked on examples only. |
| Solid 5.1 | Resource type heuristics ("can") | - | informative | "can": permission, no obligation. |
| Solid 5.1 | #server-post-uri-assignment | `sp_server_post_uri_assignment`, `srv_post_carol` | full | Checked on an example only. |
| Solid 5.2 | #server-safe-methods | `sp_server_safe_methods`, `sp_server_safe_methods_holds` | full |  |
| Solid 5.2 | #server-allow-methods | `sp_server_allow_methods`, `serve_sp_server_allow_methods` | full | Proved. |
| Solid 5.2 | #server-accept-headers | `sp_server_accept_headers`, `serve_sp_server_accept_headers` | full | Proved. |
| Solid 5.3 | Servers MUST support PUT, POST, PATCH | `act` | full |  |
| Solid 5.3 | #server-put-patch-intermediate-containers | `sp_server_put_patch_intermediate_containers`, `srv_put_intermediate` | full | Checked on an example only. |
| Solid 5.3 | #server-post-container | `sp_server_post_container`, `sp_server_post_container_holds` | full |  |
| Solid 5.3 | #server-post-container-create-resource | `sp_server_post_container_create_resource`, `sp_server_post_container_create_resource_holds` | full |  |
| Solid 5.3 | #server-post-target-not-found | `sp_server_post_target_not_found`, `serve_sp_server_post_target_not_found` | full | Proved (authorized requests). |
| Solid 5.3 | #server-put-patch-auxiliary-resource | `sp_server_put_patch_auxiliary_resource`, `serve_sp_server_put_patch_auxiliary_resource` | full | Proved for 2xx; the root ACL resource may be refused (Observation 10). |
| Solid 5.3 | #server-protect-containment (409) | `sp_server_protect_containment`, `serve_sp_server_protect_containment` | full | Proved for PUT; PATCH implemented (`actPatch`), not proved. |
| Solid 5.3 | #server-protect-contained-resource-metadata (409) | `sp_server_protect_contained_resource_metadata`, `serve_sp_server_protect_contained_resource_metadata` | full | Proved for PUT; POST, PATCH implemented, not proved. |
| Solid 5.3 | Note Conditional Update; #server-etag (MAY) | - | informative | Advice to clients and a MAY for servers; no obligation. |
| Solid 5.3.1 | #server-patch-n3-accept | `sp_server_patch_n3_accept`, `serve_sp_server_patch_n3_accept`, `actPatch`, `srv_patch` | full | A PATCH with a content type and an N3 body that is an N3 Patch is answered neither 405 nor 415 (stated for every target, which includes RDF documents); proved for the reference server; the document's example is checked by `srv_patch`. |
| Solid 5.3.1 | #server-patch-n3-advertise | `sp_server_patch_n3_advertise`, `serve_sp_server_patch_n3_advertise` | full | Proved. |
| Solid 5.3.1 | N3 Patch document format (text/n3) | `N3Doc`, `n3MediaType` | parameter | N3 parsing is a parameter. |
| Solid 5.3.1 | #server-patch-n3-patches (one or more patch resources) | `G1` | full |  |
| Solid 5.3.1 | #server-patch-n3-patch-identifier (URI or blank node) | `G2` | full |  |
| Solid 5.3.1 | #server-patch-n3-type (MAY solid:Patch) | `isPatchStmt` | full |  |
| Solid 5.3.1 | #server-patch-n3-deletes / -inserts / -where (at most one) | `G456` | full |  |
| Solid 5.3.1 | #server-patch-n3-formulae (non-nested, triples / patterns; default {}) | `G7`, `formulaOf` | full |  |
| Solid 5.3.1 | #server-patch-n3-single (exactly one patch resource) | `S1` | full |  |
| Solid 5.3.1 | #server-patch-n3-simple-type (solid:InsertDeletePatch) | `S2` | full |  |
| Solid 5.3.1 | #server-patch-n3-variables | `S3` | full |  |
| Solid 5.3.1 | #server-patch-n3-blank-nodes | `S4` | full | Observation 7. |
| Solid 5.3.1 | #server-patch-n3-invalid: 422 | `parsePatch`, `sp_server_patch_n3_invalid`, `serve_sp_server_patch_n3_invalid` | full | Proved. |
| Solid 5.3.1 | #server-n3-patch-where / -insert / -delete (Read, Append, Read and Write) | `Patch.modes`, `sp_server_n3_patch_modes`, `serve_sp_server_n3_patch_modes` | full | Proved. |
| Solid 5.3.1 | #server-patch-n3-semantics steps 1, 2, 4, 6, 7, 8 | `applyPatch`, `solutions`, `distinctMappings`, `freshenBnodes` | full | Observations 7, 8. |
| Solid 5.3.1 | #server-patch-n3-semantics-no-mapping (step 3, 409) | `sp_server_patch_n3_semantics_no_mapping_holds` | full | Proved. |
| Solid 5.3.1 | #server-patch-n3-semantics-deletions-non-empty-all-triples (step 5, 409) | `applyPatch`, `n3_example_missing_delete` | full |  |
| Solid 5.4 | Servers MUST support DELETE | `actDelete` | full |  |
| Solid 5.4 | #server-delete-protect-root-container: 405 | `sp_server_delete_protect_root_container`, `serve_sp_server_delete_protect_root_container` | full | Proved. |
| Solid 5.4 | #server-disallow-delete (Allow) | `sp_server_disallow_delete`, `serve_sp_server_disallow_delete` | full | Proved. |
| Solid 5.4 | #server-delete-remove-containment | `sp_server_delete_remove_containment`, `serve_sp_server_delete_remove_containment` | full | Proved. |
| Solid 5.4 | #server-delete-remove-auxiliary-resource | `serve_sp_server_auxiliary_resources_management` | full | Proved. |
| Solid 5.4 | #server-delete-remove-empty-container | `actDelete`, `srv_delete_containment` | full | Checked on an example (non-container); empty containers take the same branch. |
| Solid 5.4 | #server-delete-protect-nonempty-container (409 and body) | `sp_server_delete_protect_nonempty_container`, `serve_sp_server_delete_protect_nonempty_container` | full | Proved. |
| Solid 5.5 | #server-representation-turtle-jsonld | `negotiate`, `sp_server_representation_turtle_jsonld_holds` | full |  |
| Solid 5.5 | #server-representation-write-redirect (307/308) | `sp_server_representation_write_redirect`, `serve_representation_write_redirect` | full | For a representation URL different from the resource URL (given by a map `pref`), a PUT, POST, PATCH or DELETE gets 307 or 308 with the preferred URI in Location. The reference server has no distinct representation URLs (`pref` = identity), so the clause holds vacuously for it. |
| Solid 5.6 | Constraints and Problem Details (non-normative) | - | informative | Non-normative. |
| Solid 6 | #server-ldn, #client-ldn | - | parameter | Delegated to LDN. |
| Solid 7.1 | Notifications: resource server, subscription server, sender, receiver | - | parameter | Delegated to the Solid Notifications Protocol. |
| Solid 8.1 | #server-cors (allow everything; block only by status codes) | `withCors` | full | CORS never blocks in the model. |
| Solid 8.1 | #server-cors-access-control-headers | `decorate_cors` | full | Proved. |
| Solid 8.1 | #server-cors-acao-vary | `sp_server_cors_acao_vary`, `serve_sp_server_cors_acao_vary` | full | Proved. |
| Solid 8.1 | #server-cors-aceh | `sp_server_cors_aceh`, `serve_sp_server_cors_aceh` | full | Proved. |
| Solid 8.1 | #server-cors-options | `sp_server_safe_methods_holds` | full | OPTIONS needs no authorization (204). |
| Solid 8.1 | #server-cors-enumerate (SHOULD) | `serve_sp_server_cors_aceh` | full | Proved (no `*`). |
| Solid 8.1 | #server-cors-accept-acah (SHOULD) | `sp_server_cors_accept_acah`, `serve_sp_server_cors_accept_acah` | full | Proved. |
| Solid 9-10 | WebID, Solid-OIDC, WebID-TLS | `Req.agent` | parameter | Authentication outside the model. |
| Solid 11 | #server-wac-acp | `core`, `authorized` | full | The reference server uses WAC. |
| Solid 11 | #client-wac, #client-acp | `sp_client_wac`, `sp_client_wac_linkClient` | parameter | Client conformance to WAC is the part of WAC addressed to clients (`wac_client_acl_uri`); conformance to ACP is another specification and is delegated. |
| Solid 12.1.1 | Accept-Put syntax `#media-range` | `Resp.acceptPut` | simplified | The media types are strings (`Resp.acceptPut`); the grammar of a `media-range` with parameters is RFC 9110's and is the delegated part. Status simplified: media types are plain strings, not an explicit argument. |
| Solid 12.1.1 | Accept-Put implies PUT is allowed | `sp_accept_put_implies_put`, `serve_sp_accept_put_implies_put` | full | Proved. |
| Solid 12.1.1 | IANA registration template | - | informative | Registration template for the header field; no requirement on servers or clients. |
| Solid 13 | Considerations (non-normative) | - | informative | Non-normative. |

## Validation

- ACL ontology: `aclOntology_counts` (8 classes, 12 properties), `aclOntology_iris_distinct`, `aclOntology_graph_size` (93 statements, counted from the Turtle file), `append_sub_write`, `modes_sub_access`, `modes_not_sub`, `authenticated_sub_agent`, `authorization_domains`; `Mode.implies_table` (only Write implies another mode, Append).
- WAC 5.1: `eff_notes`, `eff_public`, `eff_root` (closest container with an ACL representation); general lemmas `effAcl_own`, `effAcl_inherit`, `effAcl_fuel_enough`.
- WAC 5.3.3 ASK queries: `ask1`, `ask2` (Append request granted by Append and by Write, Write not by Append), `ask3` (group membership via vcard:hasMember), `access_mode_value` (Observation 2); `accessTo_not_inherited`; 5.2 `not_applicable`.
- WAC 5.3.2: `origin_cases`, `origin_not_alone`; `srv_cors`.
- WAC 6.1: `wacAllow_ex1`, `wacAllow_ows`, `wacAllow_roundtrip`, `wacAllow_bad`, `wacAllow_unrecognised`, `wacAllow_case`; WAC 7.2: `foreign_mode`, `unrecognised_modes_ignored`, `foreign_modes_no_increase`.
- Solid 5.3.1, the document's N3 Patch example: `n3_example_rename` (Claudia Garcia becomes Alex Garcia), `n3_example_two_garcias` (409, "no other Garcia family members"), `n3_example_no_mapping`, `n3_example_missing_delete`, `n3_example_modes`, `n3_bnode_insert_422`, `n3_unbound_var_422`, `n3_two_resources_422`, `n3_untyped_422`, `n3_nested_422`, `n3_create`; `no_delete_monotone`; the same patch sent to the server: `srv_patch`.
- Reference server on a small storage (owner, append-only agent, public folder, trusted app origin): `srv_get_alice`, `srv_get_refused`, `srv_public`, `srv_acl_404`, `srv_root_acl`, `srv_delete_protect`, `srv_delete_containment`, `srv_post_carol`, `srv_no_content_type`, `srv_put_intermediate`, `srv_put_containment_409`, `srv_slash_redirect`, `srv_root_acl_keep`, `srv_storage_links`, `srv_cors`, `srv_container_repr`, `srv_post_file_405`, `srv_description`.
- No official test suite was used (the Solid conformance test harness is not part of the documents).

## Stated claims not proved

- Solid 4.2: "all resources are discoverable from a container and ... it is not possible to create orphan resources" (follows from intermediate-container creation; checked by `srv_put_intermediate`, not proved for all requests).
- Solid 3.1 trailing-slash uniqueness and WAC 3.2 root-ACL Control are stated as state predicates; that every request of the reference server preserves them is not proved.
- Solid 1.4: compatibility of Solid servers with LDP clients (non-normative claim; LDP is not imported).
- WAC Security and Privacy Review answers (no formal content).

## Observations

1. "The object of an acl:agentGroup statement is an instance of vcard:Group, where the members of the group are specified with the vcard:hasMember predicate." (WAC 4.3) against the ontology comment of `acl:agentGroup`: "The right is given to any entity which is a vcard:member of the group". Choice: `vcard:hasMember` (the document). Narrow (ontology file).
2. "acl:Access is a superclass ... It is not intended to be used for setting or matching access privileges." (WAC 4.2 Note) against the second ASK query of 5.3.3, `$requiredMode rdfs:subClassOf+ ?mode`, which matches an Authorization whose `acl:mode` is `acl:Access` for every required mode. Choice: `acl:Access` grants nothing (`access_mode_value` shows the difference). Narrow (example).
3. "an Authorization can be evaluated explicitly (via acl:accessTo) or inherited (via acl:default)" (WAC 5.3): the text does not say whether `acl:accessTo` Authorizations in an inherited container ACL apply to members, or `acl:default`-only Authorizations to the container itself. Choice: own ACL resource uses `acl:accessTo` of the resource, inherited one uses `acl:default` of the container (as the ASK queries and the ontology comment of `acl:default`). Narrow (ambiguity).
4. "the server MUST match an Authorization allowing the acl:Append or acl:Write access privilege ... on the resource to be created" (WAC 5.3.1) against the Note table: "Creating a new resource requires acl:Append and/or acl:Write access to the container" (PUT, PATCH, POST). The two are different checks (`acl:default` of the container against `acl:accessTo` of the container). Choice: the reference server requires both. Narrow (ambiguity).
5. "access-mode = "read" / "write" / "append" / "control"" (WAC 6.1 ABNF) against "When the received message fails to match an allowed pattern, clients MUST ignore the received WAC-Allow header-field. When unrecognised access parameters (such as permission groups or access modes) are found, clients MUST continue processing". An unrecognised mode fails the grammar, so the first rule discards the header the second rule asks to process. Choice: clients match a relaxed pattern (modes `1*ALPHA`) and skip unknown modes (`wacAllow_unrecognised`). Possible defect in normative text.
6. "When an HTTP request includes the Origin header, the requested operation is granted ... when there is a match for: an Authorization allowing access to the requesting agent ...; an Authorization with an acl:origin property value ...; and the required access mode is allowed for the requesting agent and the origin." (WAC 5.3.2): whether one Authorization must carry both agent and origin is open (the ontology comment says "BOTH the user AND the origin must have the required access"). Choice: per required mode, an agent match and an origin match, possibly in different Authorizations. Narrow (ambiguity).
7. "The ?insertions and ?deletions formulae MUST NOT contain blank nodes." against step 7: "with each blank node from ?insertions resulting in a newly created blank node" (Solid 5.3.1). Under the constraint step 7 never applies. Choice: both translated (`S4` rejects with 422; `freshenBnodes` implements step 7). Possible defect in normative text.
8. "find all (possibly empty) variable mappings such that all of the resulting triples occur in the dataset" (Solid 5.3.1 step 2): blank nodes in `?conditions` are not addressed (constants, or variables as in SPARQL patterns). Choice: constants. Narrow (ambiguity).
9. "the server MAY respond to requests for the latter URI with a 301 redirect" (Solid 3.1) against "When a POST method request targets a resource without an existing representation, the server MUST respond with the 404 status code" (5.3). Choice: no redirect for POST. Narrow (ambiguity).
10. "The ACL resource of the root container MUST include an Authorization allowing the acl:Control access privilege" (WAC 3.2) against "When a PUT or PATCH request targets an auxiliary resource, the server MUST create or update it" (Solid 5.3). A PUT that drops every Control Authorization from the root ACL resource cannot satisfy both. Choice: refuse with 409 (`srv_root_acl_keep`). Possible defect in normative text (interaction of the two documents).
11. "When a DELETE request targets storage's root container or its associated ACL resource, the server MUST respond with the 405 status code" (Solid 5.4): the order with respect to authorization (401/403) is not stated. Choice: 405 before authorization. Narrow (ambiguity).
12. "the server MUST match Authorizations allowing the acl:Write access privilege on the resource and the containing container" (WAC 5.3.1) against the Note table entry "DELETE ... the acl:Write access mode would be required" (resource only). Choice: both, as the normative sentence. Narrow (ambiguity, non-normative table).
13. The namespace table gives `stat` as `http://www.w3.org/ns/posix/stat` (no `#`) while the terms used are `stat:size`, `stat:mtime`. Choice: `http://www.w3.org/ns/posix/stat#`. Narrow.
14. ABNF literals are case-insensitive (RFC 5234), so `READ` is an `access-mode`; permission group names are `1*ALPHA` without stated case rules. Choice: modes case-insensitive, groups exact. Narrow.
