import Owl2Verify.SemWeb.Full.SparqlProtocol.Common
import Owl2Verify.SemWeb.Full.SparqlProtocol.Protocol
import Owl2Verify.SemWeb.Full.SparqlProtocol.GraphStore
import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolToy
import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolExamples1
import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolExamples2
import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolExamples3
import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolExamples4
import Owl2Verify.SemWeb.Full.SparqlProtocol.GraphStoreExamples
import Owl2Verify.SemWeb.Full.SparqlProtocol.Http
import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolHttp
import Owl2Verify.SemWeb.Full.SparqlProtocol.GraphStoreAllowed
import Owl2Verify.SemWeb.Full.SparqlProtocol.Multipart
import Owl2Verify.SemWeb.Full.SparqlProtocol.CompletionExamples

/-!
# SparqlProtocol: SPARQL 1.1 Protocol and SPARQL 1.1 Graph Store HTTP Protocol

Complete Lean translation of two W3C Recommendations of 21 March 2013.

* `SparqlProtocol.Common`: local RDF terms, graphs, datasets, graph stores, a mini SPARQL Update
  language for graph management, percent-encoding and UTF-8, HTTP request model.
* `SparqlProtocol.Protocol`: SPARQL 1.1 Protocol, Section 2 (query and update operations,
  dataset rules, status codes and content types, base IRI), Section 5 (conformance); decidable
  predicate `Engine.Allowed` "this response is allowed for this request".
* `SparqlProtocol.GraphStore`: Graph Store HTTP Protocol, Sections 4 and 5 (graph identification,
  GET, PUT, DELETE, POST, HEAD, PATCH) as executable functions with the stated SPARQL Update
  equivalences as theorems.
* `SparqlProtocol.ProtocolToy`, `ProtocolExamples1` to `4`, `GraphStoreExamples`: every example of
  the documents, checked.
* Completion pass (December 2026): `SparqlProtocol.Http` (RFC 2616 status codes and `Accept` with
  quality values, RFC 3986 reference resolution and `query` syntax, RFC 3987 IRI-to-URI mapping),
  `SparqlProtocol.ProtocolHttp` (HTTP-level rules of the Protocol on request/response data),
  `SparqlProtocol.GraphStoreAllowed` (the decidable relation `gsAllowed` "this response and new
  store are allowed for this request" for the Graph Store HTTP Protocol, its SHOULD-level
  refinement `gsRecommended`, and `gsHandle_allowed`), `SparqlProtocol.Multipart` (RFC 2046 / RFC 2388
  `multipart/form-data` decoding of raw bodies), `SparqlProtocol.CompletionExamples` (checks).

Coverage table: `audit/semweb/coverage/sparql-protocol.md`.
-/
