# SPARQL 1.1 Protocol and SPARQL 1.1 Graph Store HTTP Protocol: Lean translation coverage

## Documents

- SPARQL 1.1 Protocol, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-protocol/ (editors Feigenbaum, Williams, Clark, Torres). Saved: `$DATA/semweb-audit-scratch/full/sparql-protocol/src/protocol.html` (text copy `protocol.txt`). Rows below are prefixed `P`.
- SPARQL 1.1 Graph Store HTTP Protocol, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-http-rdf-update/ (editor Ogbuji). Saved: `.../src/gsp.html` (text copy `gsp.txt`). Rows below are prefixed `G`.
- Errata for SPARQL 1.1 (rev. 1.72, 2023-02-09), https://www.w3.org/2013/sparql-errata . Saved: `.../src/errata.html`. Both documents are listed with "None yet."
- Lean files: `Owl2Verify/SemWeb/Full/SparqlProtocol.lean` (umbrella) and `Owl2Verify/SemWeb/Full/SparqlProtocol/{Common,Protocol,GraphStore,ProtocolToy,ProtocolExamples1,ProtocolExamples2,ProtocolExamples3,ProtocolExamples4,GraphStoreExamples}.lean`. The module imports no other `Owl2Verify` module; RDF terms, graphs, datasets, graph stores and a mini SPARQL Update language are defined locally.

## Summary

- Inventory: 86 items (49 full, 19 simplified, 4 parameter, 14 omitted). Sections whose text is only a MAY or advice (4, 4.1) are one row each; items inside HTML comments of the source are listed as omitted.
- Lean: 2686 lines in 10 files (including the umbrella module), 68 theorems, 159 `example` checks (all examples of Section 3 of the Protocol and of Sections 4 and 5 of the Graph Store HTTP Protocol are encoded and checked; long query strings as placeholders, see limit 3).
- Limits, in plain words: (1) SPARQL parsing and evaluation, SPARQL Update execution, RDF document parsing and the HTTP protocol itself are parameters or small stand-ins; the Graph Store part gives only the six update operations that the document names a local semantics (taken from SPARQL Update). (2) Where the text says "should" or "may" the model offers a second, stricter predicate (`Recommended`) next to the allowed one; where the text is silent (non-protocol requests, errors without a code) the model allows anything and says so. (3) Bodies are abstract values (a query result, a graph), not bytes: serialisation formats and the multipart syntax are outside the model; examples use toy data that produce exactly the rows the document shows, and the examples whose query strings are long keep the document's own "EncodedQuery" abbreviation as a placeholder (percent-encoding of 600 to 5,500 characters exhausts the kernel's memory).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| P 1 | Introduction: two operations (query, update), client/service | `Operation`, `Engine` | full | no formal content beyond the operations of Section 2 |
| P 1.1 | RFC 2119 words "must", "should", "may" | `Engine.queryResponseOk` / `updateResponseOk` (MUST level), `queryResponseRecommended` / `updateResponseRecommended` (SHOULD level) | simplified | MUST-level conditions are the predicate "allowed"; SHOULD-level ones a second predicate; MAY gives the allowed alternatives |
| P 1.2 | Terminology: SPARQL Protocol client, service, endpoint, operation | `Request`, `Response`, `Engine`, `Operation` | full | endpoint is the request path |
| P 1.2 | RDF Dataset (default graph plus named graphs) | `Dataset`, `DatasetDesc`, `buildDataset` | full | graphs are retrieved by a parameter `Engine.load` |
| P 2 | "All HTTP requirements for requests and responses must be followed" | `Request.contentLengthOk`, `Status.*`, `hdr`, `mediaTypeOf` | simplified | only the HTTP rules the protocol uses are modelled (header lookup, media type, charset, Content-Length, Accept, status classes); the rest of RFC 2616 is delegated |
| P 2.1 | query operation: GET or POST; exactly one `query`; zero or more `default-graph-uri`, `named-graph-uri` | `Request.asQueryRequest`, `QueryRequest` | full | |
| P 2.1 | Table of the three bindings (method, parameters, content type, body) | `QueryBinding`, `Request.asQueryRequest` | full | the "Query String Parameters: None" cell of the URL-encoded POST row is enforced literally |
| P 2.1 | Response is XML, JSON, CSV/TSV results or an RDF serialisation, by query form and content negotiation | `ResultsFormat`, `RdfFormat`, `RespBody`, `QueryResult.matchesForm` | full | |
| P 2.1.1 | query via GET: percent-encoded parameters, `&` separated, any order, no message body | `asQueryRequest` (GET branch), `parseParams`, `asQueryRequest_get_nobody` | full | RFC 3986 decoding implemented (`pctDecode`) |
| P 2.1.2 | query via POST with URL-encoded parameters, `application/x-www-form-urlencoded` | `asQueryRequest` (POST branch 1) | full | `+` is read as a space in the form body (HTML convention) |
| P 2.1.3 | query via POST directly, `application/sparql-query`, UTF-8 only, dataset parameters in the URL | `asQueryRequest` (POST branch 2), `utf8Only` | full | charset check on the `Content-Type` parameter |
| P 2.1.4 | Dataset from protocol parameters or `FROM`/`FROM NAMED`; protocol wins on difference | `effectiveQueryDataset`, `effective_protocol_wins`, `effective_query_from`, `effective_default`, `effective_same` | full | protocol dataset replaces the query's as a whole (see Observations) |
| P 2.1.4 | "a service may reject a query with 400 if it does not allow clients to specify the dataset" | `Engine.allowsClientDataset` | simplified | any 4XX/5XX is already allowed for a parsable query, so the flag has no further effect in `queryResponseOk` |
| P 2.1.4 | "implementations may execute against an implementation-defined default dataset" | `Engine.defaultDataset` | parameter | |
| P 2.1.5 | Clients should use content negotiation | `respectsAccept`, `Request.accepts` | simplified | `q` values are ignored; it is a client-side expectation, not part of `Allowed` |
| P 2.1.6 | success: should be 2XX, may be 3XX | `queryResponseOk`, `queryResponseRecommended` | full | |
| P 2.1.6 | 2XX body: results document (SELECT, ASK) or RDF graph (DESCRIBE, CONSTRUCT) | `RespBody.represents`, `query_success_shape` | full | body is an abstract result (`QueryResult`), not bytes |
| P 2.1.6 | content type must be the media type of the body format | `RespBody.mediaType`, `ResultsFormat.mediaType`, `RdfFormat.mediaType`, `Response.contentType` | full | media types of the four results formats and four RDF formats |
| P 2.1.7 | failure: 400 for illegal query, 500 for failure or refusal, other 4XX/5XX for other conditions; body implementation-defined | `queryResponseOk`, `query_syntax_error_400` | full | the 500-versus-other split is not decidable from the request, so any 4XX/5XX is allowed for a parsable query |
| P 2.1 | SPARQL grammar ("legal sequence of characters") | `Engine.parseQuery` | parameter | |
| P 2.1 | query evaluation | `Engine.evalQuery`, `Engine.eval_form` | parameter | one hypothesis: result shape matches query form |
| P 2.2 | update operation: POST only; exactly one `update`; zero or more `using-graph-uri`, `using-named-graph-uri` | `Request.asUpdateRequest`, `UpdateRequest`, `asUpdateRequest_post` | full | |
| P 2.2 | Table of the two bindings | `UpdateBinding`, `Request.asUpdateRequest` | full | |
| P 2.2.1 | update via POST with URL-encoded parameters | `asUpdateRequest` (branch 1) | full | |
| P 2.2.2 | update via POST directly, `application/sparql-update` | `asUpdateRequest` (branch 2) | full | charset rule of 2.1.3 applied too (the text of 2.2.2 does not state it) |
| P 2.2.3 | Graph Store versus dataset | `GraphStore`, `Dataset`, `GraphStore.toDataset` | full | |
| P 2.2.3 | error to give `using-*` parameters with an operation that has `USING`, `USING NAMED` or `WITH` | `updateDatasetConflict`, `updateDatasetConflict_iff`, `update_conflict_failure` | full | the status code of this error is not stated; any 4XX/5XX allowed |
| P 2.2.3 | each `using-graph-uri=g` is a `USING <g>` of every operation; likewise `USING NAMED` | `applyProtocolDataset`, `effectiveUpdateOps`, `applyProtocolDataset_using`, `effectiveUpdateOps_length`, `effectiveUpdateOps_noparams` | full | applied to every operation, also those where `USING` is not meaningful (INSERT DATA), as the text says |
| P 2.2.4 | success: should be 2XX, may be 3XX; body implementation-defined | `updateResponseOk`, `updateResponseRecommended` | full | |
| P 2.2.5 | failure: should be 400 for illegal update, 500 for failed execution; other 4XX/5XX | `updateResponseOk`, `updateResponseRecommended`, `update_syntax_error_failure` | full | SHOULD-level in the text, so only `updateResponseRecommended` fixes 400/500 |
| P 2.2 | SPARQL Update grammar and execution | `Engine.parseUpdate`, `Engine.execUpdate` | parameter | |
| P 2.2 | effect on the Graph Store of a successful update | `Engine.exchangeOk` | simplified | success means the store becomes the result of `execUpdate`; nothing is said about failed updates |
| P 2.3 | Base IRI: embedded `BASE`, else the service's own; no dereferencing | `effectiveBase`, `Engine.baseIri`, `resolveIri` | simplified | RFC 3986 5.2 resolution is a parameter `resolve` |
| P 3 | Introduction to examples (EncodedQuery, UnencodedQuery abbreviations) | `pctEncode`, `pEncoded*` placeholders in `ProtocolToy` | simplified | the abbreviations are kept as placeholders (`EncodedQuery313`, ...) because kernel evaluation of the percent-encoding of the 600 to 5,500 character queries exhausts memory; the exact query texts are constants (`qConstruct`, ..., `qLong`) and the encoder is checked against the document's explicit encodings for 3.1.1, 3.1.2, 3.2.1, 3.2.4 and on the i18n escapes of 3.1.13 |
| P 3.1.1-3.1.13 | thirteen query examples | `ex311Req` ... `ex3113Req` and responses (`ProtocolExamples1`, `2`, `4`) | simplified | all thirteen traces are encoded and checked; 3.1.3 to 3.1.13 use the document's own abbreviation placeholders for the query string; partial result bodies ("...") are completed by toy data |
| P 3.2.1-3.2.6 | six update examples | `ex321Req` ... `ex326Req` (`ProtocolExamples3`) | simplified | 3.2.5 uses a placeholder for the 330-character encoded update (its exact body is used for the `Content-Length` check); WHERE-based updates are no-ops of the toy engine; the dataset treatment is checked |
| P 4 / 4.1 | Policy considerations, Security (denial of service, proxying, may restrict, may refuse, may omit update, authentication, look-alike IRIs) | `Engine.supportsUpdate`, `Engine.supportsQuery` | simplified | every sentence is a MAY or advice to users; the only formal content is that update is optional |
| P 5 | Conformance: status of the parts of the document | `PartStatus`, `partStatus` | full | |
| P 5 | A conformant service must implement query or update; may implement both; must follow Section 4 | `Engine.Conformant`, `conformant_implements` | full | Section 4 adds no condition (only MAY) |
| P 6 | Changes since previous Recommendation | none | omitted | informative |
| P A | References | none | omitted | informative list; RFCs are parameters or delegated |
| G 1 | Introduction: interface constraints, SPARQL Update equivalents shown "for clarity" | `putOps`, `deleteOps`, `postOps`, `postNewOps`, `constructAll` | full | |
| G 2 | Terminology (Graph Store, Graph IRI, RDF graph content, RDF payload, request IRI) | `GraphStore`, `GraphTarget`, `Payload`, `Request.requestIri` | full | URI/IRI conversion is delegated |
| G 2 | "Servers ... MUST interpret request messages as graph management operations" | `gsHandle` | full | |
| G 3 | Protocol model: operations remove, create, replace, add; compliant implementation MUST accept requests | `gsHandle` | full | exception for security is `GSConfig.authorised` |
| G 4 | Graph identification, direct and indirect | `GraphTarget`, `identify` | full | |
| G 4.1 | Direct: the request IRI identifies the graph content | `identify` (final branch) | full | |
| G 4.2 | Indirect: `graph=` percent-encoded IRI; MUST be absolute else 400 | `identify`, `isAbsoluteIri`, `bad_indirect_400` | full | absolute-IRI check implemented, full IRI grammar delegated |
| G 4.2 | `default` query component identifies the default graph | `identify` | full | |
| G 4.2 | Graph Store IRI identifies the store; the full request IRI identifies the same content | `GraphTarget.graphStore`, `GSConfig.storeIri` | full | |
| G 4.2 | OPTIONS to the Graph Store and service description (inside a comment of the document) | none | omitted | the passage is commented out in the Recommendation |
| G 4.3 | Resolving relative references | none | omitted | commented out in the Recommendation (table of contents has it only as a comment) |
| G 5 | Equivalent SPARQL Update, `<graph_uri>`, default graph has no graph mention | `GSOp`, `GSOp.exec`, `GSOp.execSeq` | simplified | SPARQL Update delegated; the six operations the document uses are given the semantics of SPARQL Update 3.1/3.2 |
| G 5 | GET without Accept returns RDF/XML, Turtle or N-Triples | `chooseFormat`, `GSConfig.defaultFormat_ok` | full | |
| G 5 | PUT/POST parse by Content-Type; without it SHOULD parse as RDF/XML; MAY guess | `parseSingle`, `parsePart`, `GSConfig.parse`, `GSConfig.guessType` | full | the guess routine is a parameter |
| G 5 | multipart/form-data: multiple RDF documents, one per file | `Payload.multipart`, `Part`, `parseParts` | simplified | multipart syntax parsing is delegated; parts arrive parsed |
| G 5 | Conditional requests via If-Modified-Since etc. handled per RFC 2616 | none | omitted | delegated to HTTP |
| G 5 | Reference to RFC 2616 | none | omitted | |
| G 5.1 | Use HTTP status codes; 400 on parse failure; 405; 404; 415; 401/403 in Security | `gsHandle`, `gsPut`, `gsPost`, `GSResponse.status` | full | 405 for unsupported verbs; see Observations for 405 on the Graph Store |
| G 5.2 | GET returns a serialisation of the graph; equal to `CONSTRUCT { ?s ?p ?o } WHERE { GRAPH <g> { ?s ?p ?o } }` | `gsGet`, `constructAll`, `get_named_construct` | simplified | the two CONSTRUCT queries are evaluated by a local definition, not a general evaluator |
| G 5.2 | default graph GET equals `CONSTRUCT { ?s ?p ?o } WHERE { ?s ?p ?o }` | `get_default_construct` | simplified | as above |
| G 5.2 | response SHOULD be cacheable; 406 SHOULD be returned for unsupported formats | `gsGet` (406 branch) | simplified | cache headers not modelled |
| G 5.2.1 | Ambiguity regarding the range of GET (informative) | none | omitted | informative, no formal content |
| G 5.3 | PUT stores the payload as graph content; equals `DROP SILENT GRAPH; INSERT DATA` | `gsPut`, `putStore`, `putOps`, `put_named_equiv`, `put_default_equiv` | full | |
| G 5.3 | existing content: 200 or 204; new content: 201 | `put_new_201`, `put_existing_204` | full | the function answers 204; both are allowed |
| G 5.3 | empty graph creation, 400 where an empty body is not appropriate | `gsPut` via `GSConfig.parse` | simplified | decided by the parser parameter |
| G 5.3 | MUST NOT apply the request to some other resource | `putStore` | full | only the identified graph changes (`put_then_get`, `put_idempotent`) |
| G 5.4 | DELETE; 404 when missing; `DROP GRAPH` / `DROP DEFAULT` | `gsDelete`, `deleteStore`, `deleteOps`, `delete_named_equiv`, `delete_default_equiv`, `delete_named_missing`, `delete_missing_404` | full | |
| G 5.4 | 200, 204 or 202; override by human intervention gives 403 | `gsDelete`, `GSConfig.deleteOverridden` | simplified | the function answers 204 or 403; 202 (deferred action) is not modelled |
| G 5.5 | POST on graph content merges the payload; equals `INSERT DATA` | `gsPost`, `postStore`, `postOps`, `post_named_equiv`, `post_default_equiv`, `post_monotone` | full | |
| G 5.5 | multipart POST merges all documents | `parseParts`, `gsPost` | full | |
| G 5.5 | POST on the Graph Store creates a graph, 201 with `Location`, different from the request IRI, no existing graph | `gsPost`, `postNewStore`, `postNewOps`, `post_new_equiv`, `post_store_201`, `GSConfig.fresh_new`, `GSConfig.fresh_ne` | full | fresh IRI is a parameter with the two properties as fields |
| G 5.5 | graph IRI identifying neither store nor content: 404 | `gsPost`, `post_missing_404` | full | conflicts with the stated equivalence for a missing graph (Observations) |
| G 5.5 | empty body: SHOULD 204 | `gsPost`, `post_empty_204` | full | |
| G 5.5 | POST also serves SPARQL Query/Update over SPARQL Protocol | none | omitted | remark, no formal content |
| G 5.6 | HEAD identical to GET without message body | `gsHead`, `head_eq_get_without_body`, `head_no_body`, `head_status_eq_get` | full | |
| G 5.6 | HEAD response MAY be cacheable, stale cache entries | none | omitted | caching not modelled |
| G 5.7 | PATCH with SPARQL Update body; 422 when more than one graph or another graph is changed | `gsPatch`, `patch_equiv`, `patch_other_graph_422` | simplified | patch language is the `GSOp` fragment (a parameter `GSConfig.parseUpdate` parses it); informative section; 404/405/415/400/500 are the model's choices |
| G 5.7 | difference between PUT and PATCH | `put_named_equiv`, `patch_equiv` | full | |
| G 5.8 | Protocol service discovery (OPTIONS) | none | omitted | the section and the one that follows are commented out in the Recommendation; OPTIONS is answered with 405 |
| G 6 (comment) | Conditional requests | none | omitted | commented out in the Recommendation |
| G 6 | Security considerations: 401, 403, not required to carry out requests contrary to policy | `GSConfig.authorised`, `gsHandle` | simplified | policy is a parameter; 403 used, 401 left to the policy |
| G 7 | References | none | omitted | |
| G 8 | Acknowledgements, change log | none | omitted | informative |
| G (comment) | Conformance ("@@Additional input is needed") | none | omitted | placeholder commented out; the document defines no conformance levels |
| G 4/5 | Examples: direct GET, indirect GET, `?default`, PUT, POST (store and graph), DELETE, GET equivalence, PATCH | `GraphStoreExamples` | full | placeholders replaced by concrete IRIs and documents |


## Validation

All checks are `example`/`theorem` statements proved by `decide`, `decide +kernel` or short proofs.

Protocol, Section 3 (files `ProtocolToy.lean`, `ProtocolExamples1.lean` to `ProtocolExamples4.lean`): every trace is a `Request`/`Response` pair.
- 3.1.1 to 3.1.13: the GET/POST request is classified by `asQueryRequest` (binding, query text, dataset URIs); the encoder reproduces the document's encoded strings for 3.1.1 (`pctEncode qCreator = enc311`), 3.2.1 and 3.2.4, and the UTF-8 escapes of the kanji of 3.1.13 (the whole 3.1.13 query is a placeholder); the document's response is accepted by `Engine.Allowed` for a toy engine whose data produce exactly the rows shown. Negative checks: the service-default answer to 3.1.2 is refused; in 3.1.8 the answer computed from the query's own dataset is refused and the protocol-dataset answer is accepted; for 3.1.9 only 400 is accepted (a 500 or a 200 is refused); for 3.1.10 only a failure is accepted and the 200 is refused; a 303 is allowed but not recommended; a wrong `Content-Type` is refused; the `Accept` check of 3.1.3 refuses N-Triples.
- 3.1.11 and 3.1.12: URL-encoded and direct POST with the query abbreviated as in the document; both bindings yield the same parsed query and dataset. The 5,517-character query text is a constant (`qLong`) but is not evaluated.
- 3.2.1 to 3.2.6: `asUpdateRequest` for all six, `Content-Length` checks (62 and 27 octets hold; the 130 of 3.2.5 does not), the effect on the store (3.2.1 inserts the triple resolved against the base IRI; 3.2.4 turns `<old>` into `<new>`), the effective operations with the protocol dataset added (3.2.3), and 3.2.5 = 3.2.6.
- Rules checked on derived requests: `using-graph-uri` with a `WITH` clause is refused, an illegal update string is refused with 400/500 and not with 200, a GET with a body is not a query request, a wrong charset is rejected, a request fitting both bindings exists.

Graph Store HTTP Protocol (file `GraphStoreExamples.lean`): 4.1 direct GET `/rdf-graphs/employees`; 4.2 indirect GET with `graph=http%3A//www.example.com/other/graph`, with `default`, with a non-absolute IRI (400); 5.1 codes 400, 404, 405, 415, 403; 5.2 GET with and without `Accept` (default format; 406); 5.3 PUT creating (201) and replacing (204), default graph, empty body, missing `Content-Type`; 5.4 DELETE (204, 404, default graph, override 403); 5.5 POST merging, multipart, empty body, missing graph (404), POST to the Graph Store (201, `Location`); 5.6 HEAD; 5.7 PATCH (applied, 422). The equivalences with the document's SPARQL Update requests are theorems `put_named_equiv`, `put_default_equiv`, `delete_named_equiv`, `delete_default_equiv`, `post_named_equiv`, `post_default_equiv`, `post_new_equiv`, `get_named_construct`, `get_default_construct`, `head_eq_get_without_body`, `patch_equiv`, and are also run on the toy store.

No official test suite applies: the W3C SPARQL 1.1 protocol tests are manifest entries run against live endpoints.

Earlier fragment modules: none exist for this area (no `SparqlProtocol` or `GraphStore` module in `Owl2Verify/SemWeb/`, no report in `audit/semweb/`), so there are no earlier findings to reproduce.

## Stated claims not proved

- "The response to such request SHOULD be made cacheable" (GSP 5.2) and the HEAD cache rule (5.6): caching is not modelled.
- GSP 5.4: a 202 reply for a not yet enacted deletion: not modelled (the function answers 204).
- The status-code requirements of GSP Section 5 are theorems only for the branches listed in the table (`put_new_201`, `put_existing_204`, `delete_missing_404`, `get_missing_404`, `post_store_201`, `post_missing_404`, `post_empty_204`, `bad_indirect_400`, `other_method_405`, `patch_other_graph_422`). A single theorem "every `gsHandle` answer is among the statuses the text allows" is not proved; the branches not listed are checked by examples only.
- Well-formedness of the store (each graph name once) is not proved to be preserved by `gsHandle`; no claim of the specifications needs it.
- That a conformant behaviour exists (`Engine.Conformant` is satisfiable) is not proved.
- "Equivalent" for the default graph in GSP 5.2 (CONSTRUCT) is proved against a local evaluation of the two queries, not against a general query evaluator (the evaluator is a parameter in Part 1).

## Observations

No earlier audit covers these two specifications; all of the following are new relative to `audit/semweb/`.

1. Request that is both a query and an update (Protocol 2.1, 2.2). Quote (2.1): "Client requests for this operation must include exactly one SPARQL query string (parameter name: query)" and (2.2) "exactly one SPARQL update request string (parameter name: update)". A URL-encoded POST whose body has both `query=` and `update=` satisfies both tables; the text does not say which operation it is. Choice: both readings are classified; the response is allowed if it is correct for either (`exBothReq` shows such a request exists). Possible specification gap.
2. Table versus text (Protocol 2.1, 2.1.2). The table gives "Query String Parameters: None" for the URL-encoded POST, but 2.1.2 only says the parameters go "within the request body". Choice: the table is taken literally (a URL parameter named like a protocol parameter makes the request non-conforming); services that accept such requests are outside the model. Wording gap.
3. Partial dataset in the protocol request (Protocol 2.1.4). Quote: "If different RDF Datasets are specified in both the protocol request and the SPARQL query string, then the SPARQL service must execute the query using the RDF Dataset given in the protocol request." When the protocol gives only `default-graph-uri` and the query has `FROM NAMED`, "the RDF Dataset given in the protocol request" is not defined. Choice: the protocol dataset replaces the query's as a whole as soon as one of its two lists is non-empty (this matches example 3.1.8).
4. Two uses of 400 (Protocol 2.1.4, 2.1.7). Quote: "a service may reject a query with HTTP response code 400 if the service does not allow protocol clients to specify the RDF Dataset" and "400 if the SPARQL query supplied in the request is not a legal sequence of characters". A client cannot tell the two apart; in the model both are allowed (any failure for a parsable query).
5. Error code for `using-*` with `USING` (Protocol 2.2.3). Quote: "It is an error to supply the using-graph-uri or using-named-graph-uri parameters when ... an operation that uses the USING, USING NAMED, or WITH clause." No status code is given and 2.2.5 only names 400 for illegal syntax. Choice: any 4XX/5XX.
6. "for every operation" (Protocol 2.2.3). Quote: "treat each occurrence of the using-graph-uri=g parameter ... as if a USING <g> clause were included for every operation in the SPARQL 1.1 Update request". `USING` exists only in `DELETE/INSERT ... WHERE`; for `INSERT DATA`, `LOAD`, `CLEAR`, `DROP`, ... the clause is not in the grammar, so "as if" has no meaning there. Choice: the clause is added to every operation record (`applyProtocolDataset`), which is harmless for operations that ignore it.
7. Direct `application/sparql-update` charset (Protocol 2.2.2). The UTF-8 sentence appears only in 2.1.3 ("Note that UTF-8 is the only valid charset here"). Choice: applied to both direct POST bindings.
8. ASK in CSV/TSV (Protocol 2.1.6). Quote: "a SPARQL Results Document in XML, JSON, or CSV/TSV format (for SPARQL Query forms SELECT and ASK)". The CSV/TSV format document defines SELECT results only; the type `RespBody.results .csv (.ask b)` is accepted by the model as the text reads. Wording gap against the other Recommendation.
9. Section 4 and conformance (Protocol 5, 4). Quote: "must be consistent with the normative constraints (indicated by [RFC2119] keywords) described in 4. Policy Considerations." Section 4.1 contains only "may" statements for services and one "must take care" addressed to users of SPARQL, so the clause constrains no service behaviour. Choice: it adds no condition to `Engine.Conformant`.
10. Wrong `Content-Length` in example 3.2.5 (Protocol 3.2.5). The trace has "Content-Length: 130" (the value of 3.2.4) but the body printed is 457 octets (`ex325Req.contentLengthOk = false`). Likewise example 3.1.11 states "Content-Length: 9461"; the document's query text, URL-encoded, is 9579 octets, so the printed query differs in whitespace from the traced one (not checkable).
11. Trailing newline (Protocol 3.1.1, 3.1.2). The printed query has no final newline, but the encoded trace ends in `%0A`. Choice: the tested query text has the final newline.
12. Section number (Graph Store 3). Quote: "with the exception of security considerations such as those discussed in section 7". Security Considerations is Section 6; Section 7 is References.
13. Query strings other than `graph=..` and `default` (Graph Store 4.2). Quote: "a query component comprised of the string default can be used to indicate that the operation indirectly identifies the default graph". Nothing is said about `graph` given twice, `graph` together with `default`, or other query parameters. Choice: two `graph` values or `graph` with `default` give 400; a query on the Graph Store IRI without `graph` identifies the full request IRI directly.
14. GET, PUT, DELETE on the Graph Store IRI itself (Graph Store 4.2, 5). Only POST is defined for the Graph Store ("If the request IRI identifies the underlying Graph Store"). Quote (5.1): "A request using an unsupported HTTP verb in conjunction with a malformed or unsupported request syntax MUST receive a response with a 405 Method Not Allowed." The "in conjunction with" is ambiguous (and/or). Choice: 405 for any method outside the six, and for the other five on the Graph Store IRI.
15. POST to a graph that does not exist (Graph Store 5.5). Quotes: "MUST be understood as a request that the origin server perform an RDF merge ... INSERT DATA { GRAPH <graph_uri> { .. RDF payload .. } }" and "If the graph IRI does not identify either a Graph Store or RDF graph content, the origin server should respond with a 404 Not Found." `INSERT DATA` creates the graph, 404 does not. Choice: 404 and no change; the equivalence theorem `post_named_equiv` requires the graph to exist, and the model shows the divergence (`GraphStoreExamples`). Internal inconsistency of the document.
16. Empty body on the Graph Store (Graph Store 5.5). Quotes: "the origin server MUST create a new RDF graph comprised of the statements in the RDF payload and return a designated graph IRI ... 201 Created" and "In either case, if the request body is empty, the implementation SHOULD respond with 204 No Content." For POST to the Graph Store the MUST (201 and a new graph) and the SHOULD (204) conflict. Choice: 204, nothing created.
17. Example host mismatch (Graph Store 5.5). The example response has "Location: http://example.com/rdf-graphs/newGraph1" and the text says the new IRI "is different from http://www.example.com/rdf-graphs", while the request goes to host `example.com`; the store IRI is thus `http://example.com/rdf-graphs`, not the one named in the text. Choice: the model compares with the store IRI of the configuration.
18. DELETE of the default graph (Graph Store 5.4). Quote: "If there is no such RDF graph content in the Graph Store, the server MUST respond with a 404 Not Found". The default graph always exists, so `DELETE ?default` can never be 404; `DROP DEFAULT` only empties it. Choice: 204.
19. Empty graph creation (Graph Store 5.3). Quote: "Developers should refer to [SPARQL-UPDATE] for the specifics of how to handle empty graphs." Whether `INSERT DATA { GRAPH <g> { } }` creates `<g>` is left to the update specification; the model's `GSOp.insertData` creates the graph, which makes the PUT equivalence hold for an empty payload.
20. Status codes outside the cited HTTP RFC (Graph Store 5.7). `422 Unprocessable Entity` and the `PATCH` method are not in RFC 2616, the only HTTP reference of the document. Informative section; the model uses both as written.
21. Parts that are commented out. The Recommendation's source contains, inside HTML comments, section 4.3 "Resolving Relative References", section 5.8 "Protocol Service Discovery", section 6 "Conditional Requests" and a Conformance section ("@@Additional input is needed regarding whether specific language ... is needed to determine levels of conformance"). They are not rendered and are not translated; the Graph Store HTTP Protocol therefore has no conformance section.

22. Unreducible library functions. `String.toNat?` and similar library string functions do not reduce in the kernel; the model uses its own digit parser (`parseNat?`) and character-list functions so that every statement is decided by `decide +kernel`. Not a defect of the specifications.
