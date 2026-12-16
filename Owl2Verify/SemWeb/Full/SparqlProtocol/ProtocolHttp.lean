import Owl2Verify.SemWeb.Full.SparqlProtocol.Protocol
import Owl2Verify.SemWeb.Full.SparqlProtocol.Http

/-!
# SPARQL 1.1 Protocol: rules on HTTP data added in the completion pass (December 2026)

* 2.1.6 / 2.2.4 "The SPARQL Protocol uses the response status codes defined in HTTP":
  `Engine.responseOkHttp` / `Engine.AllowedHttp` add RFC 2616 6.1.1 to `Engine.responseOk`.
* 2.1.4 "a service may reject a query with HTTP response code 400 if the service does not allow
  protocol clients to specify the RDF Dataset": `Engine.datasetRefusal`, `dataset_refusal_allowed`.
* 2.1.5 content negotiation with quality values (RFC 2616 14.1): `respectsAcceptQ`.
* 2.1.1, 2.1.2, 2.2.1 "clients must URL percent encode [RFC3986] all parameters":
  `Request.clientEncodingOk`.
* 2.3 base IRI with RFC 3986 5.2 resolution transcribed (`rfc3986Resolve`): `resolveRfc3986`.
-/

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

/-- 2.1.6 / 2.2.4: "The SPARQL Protocol uses the response status codes defined in HTTP to indicate
the success or failure of an operation" together with Section 2 "All HTTP requirements for requests
and responses must be followed": the response's status code is one RFC 2616 defines, and the
response is allowed by `Engine.responseOk`. -/
def Engine.responseOkHttp (e : Engine) (st : GraphStore) (r : Request) (resp : Response) : Bool :=
  Status.definedInRfc2616 resp.status && e.responseOk st r resp

/-- The `Prop` form. -/
def Engine.AllowedHttp (e : Engine) (st : GraphStore) (r : Request) (resp : Response) : Prop :=
  e.responseOkHttp st r resp = true

instance (e : Engine) (st : GraphStore) (r : Request) (resp : Response) :
    Decidable (e.AllowedHttp st r resp) := inferInstanceAs (Decidable (_ = true))

/-- Section 2 "All HTTP requirements for requests and responses must be followed": the HTTP
requirements the model does not spell out (message syntax, caching, connection management,
conditional requests, and the rest of RFC 2616) are the explicit argument `rfc2616`, a predicate
on the exchange standing for conformance to RFC 2616; the rest is `Engine.responseOkHttp`. -/
def Engine.responseOkRfc2616 (rfc2616 : Request → Response → Bool) (e : Engine) (st : GraphStore)
    (r : Request) (resp : Response) : Bool :=
  e.responseOkHttp st r resp && rfc2616 r resp

theorem Engine.responseOkRfc2616_http (rfc2616 : Request → Response → Bool) (e : Engine)
    (st : GraphStore) (r : Request) (resp : Response)
    (h : e.responseOkRfc2616 rfc2616 st r resp = true) : e.responseOkHttp st r resp = true := by
  simp only [Engine.responseOkRfc2616, Bool.and_eq_true] at h
  exact h.1

theorem Engine.allowedHttp_allowed (e : Engine) (st : GraphStore) (r : Request) (resp : Response)
    (h : e.AllowedHttp st r resp) : e.Allowed st r resp := by
  simp only [Engine.AllowedHttp, Engine.responseOkHttp, Bool.and_eq_true] at h
  exact h.2

/-- 2.1.4: the refusal a service that does not allow protocol clients to specify the RDF Dataset
may give: status 400, for a request that specifies a dataset. -/
def Engine.datasetRefusal (e : Engine) (q : QueryRequest) (resp : Response) : Bool :=
  !e.allowsClientDataset && !q.dataset.isEmpty && resp.status == 400

/-- 2.1.4: such a refusal is an allowed answer to a query the service implements and can parse.
(Any failure is allowed for a parsable query, so the MAY adds no new answer; this theorem shows it
is covered.) -/
theorem dataset_refusal_allowed (e : Engine) (q : QueryRequest) (resp : Response) (pq : ParsedQuery)
    (hs : e.supportsQuery = true) (hp : e.parseQuery q.query = some pq)
    (h : e.datasetRefusal q resp = true) : e.queryResponseOk q resp = true := by
  simp only [Engine.datasetRefusal, Bool.and_eq_true, beq_iff_eq] at h
  simp [Engine.queryResponseOk, hs, hp, h.2, Status.isFailure, Status.is4xx]

/-- 2.1.5 "Protocol clients should use HTTP content negotiation [RFC2616] to request response
formats that the client can consume": the response's body format has a quality above 0 under the
request's `Accept` header (RFC 2616 14.1 with `q` values and media-range precedence). -/
def respectsAcceptQ (r : Request) (resp : Response) : Bool :=
  match resp.body.mediaType with
  | some mt => r.acceptsQ mt
  | none => true

/-- The request body of a URL-encoded POST, when the request has that content type. -/
def Request.formBody? (r : Request) : Option String :=
  if r.mediaType == some "application/x-www-form-urlencoded" then r.bodyText else none

/-- 2.1.1, 2.1.2, 2.2.1: "clients must URL percent encode all parameters": the query component and,
for a URL-encoded POST, the body consist of RFC 3986 `query` characters and well-formed `%HH`
escapes (a client-side rule; a service may still accept other requests). -/
def Request.clientEncodingOk (r : Request) : Bool :=
  r.queryWellEncoded &&
  match r.formBody? with
  | some b => isQueryString b.toList
  | none => true

/-- 2.3: a relative IRI in a query or update request is resolved against the embedded `BASE`, else
the service's base IRI, by the algorithm of RFC 3986 5.2 (transcribed in `Http.lean`). -/
def resolveRfc3986 (e : Engine) (embedded : Option IRI) (ref : IRI) : IRI :=
  resolveIri rfc3986Resolve e embedded ref

theorem resolveRfc3986_base (e : Engine) (ref : IRI) :
    resolveRfc3986 e none ref = rfc3986Resolve e.baseIri ref := rfl

theorem resolveRfc3986_embedded (e : Engine) (b ref : IRI) :
    resolveRfc3986 e (some b) ref = rfc3986Resolve b ref := rfl

end Owl2Verify.SemWeb.Full.SparqlProtocol
