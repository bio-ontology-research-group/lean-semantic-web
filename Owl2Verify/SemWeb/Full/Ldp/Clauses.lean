import Owl2Verify.SemWeb.Full.Ldp.Server
/-!
  Owl2Verify.SemWeb.Full.Ldp.Clauses

  One `Prop`-valued predicate per MUST / MUST NOT clause (and per SHOULD clause that has
  checkable content) of Linked Data Platform 1.0, over a transition: a request `rq` served in
  state `σ` giving response `rs` and state `σ'` (`Tr`), or over a graph or a state.  A
  predicate is a statement about ANY server (it takes `σ σ' rq rs` as arguments); the theorems
  of `Ldp.Proofs` show that `serve` satisfies them.

  Names: `c<section>_<clause>`, for instance `c4_2_1_3` is clause 4.2.1.3.
  Clauses that are obligations of clients, or have no formal content (reuse of vocabularies,
  natural-language constraints documents), are listed in the coverage file, not here.
-/

namespace Owl2Verify.SemWeb.Full.Ldp

/-- The request is to a resource the server hosts (an LDPR). -/
def Hosted (σ : Server) (rq : Req) (r : Res) : Prop := σ.get? rq.uri = some r

/-- The status is in the 4xx range. -/
def Is4xx (rs : Resp) : Prop := 400 ≤ rs.status ∧ rs.status < 500

/-- The status is in the 2xx range. -/
def Is2xx (rs : Resp) : Prop := 200 ≤ rs.status ∧ rs.status < 300

/-- A `Link: <target>; rel="type"` header is present. -/
def HasTypeLink (rs : Resp) (target : String) : Prop :=
  ∃ l ∈ rs.links, l.target = target ∧ l.rel = "type"

/-! ## 4.2 Resource -/

/-- 4.2.1.3: "LDP server responses MUST use entity tags (either weak or strong ones) as
response ETag header values, for responses that contain resource representations or
successful responses to HTTP HEAD requests." -/
def c4_2_1_3 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) →
  (rs.graph.isSome ∨ rs.nrBody.isSome ∨ (rq.method = .HEAD ∧ Is2xx rs)) → rs.etag.isSome

/-- 4.2.1.4: "LDP servers exposing LDPRs MUST advertise their LDP support by exposing a HTTP
Link header with a target URI of http://www.w3.org/ns/ldp#Resource, and a link relation type
of type ... in all responses to requests made to an LDPR's HTTP Request-URI." -/
def c4_2_1_4 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → HasTypeLink rs V.Resource

/-- 4.2.1.5: "LDP servers MUST assign the default base-URI for relative-URI resolution to be
the HTTP Request-URI when the resource already exists, and to the URI of the created resource
when the request results in the creation of a new resource." -/
def c4_2_1_5 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) →
  rs.baseUri = (if rq.method = .POST ∧ rs.status = 201 then rs.location else some rq.uri)

/-- 4.2.1.6, "requests that fail due to violation of those constraints": a create or update
request to an LDPR whose content violates a constraint of the server on what clients may
create or update: for PUT, content the server's own constraint rejects (`Policy.acceptable`,
4.2.4.4) or that changes LDP-server-managed triples (`offending`, 4.2.4.3); for PATCH, the
same for the patched graph; for POST, content the constraint rejects (resolved against some
base, the URI the server will assign) or that supplies containment triples. -/
def FailsByConstraint (P : Policy) (σ : Server) (rq : Req) : Prop :=
  ∃ r, Hosted σ rq r ∧
   ((rq.method = .PUT ∧ ∃ g, rq.body = .rdf g ∧
       (P.acceptable (g.map (resolveTriple P r.uri)) = false ∨
        offending σ r (g.map (resolveTriple P r.uri)) ≠ [])) ∨
    (rq.method = .PATCH ∧ ∃ g, rq.patch (effGraph σ r) = some g ∧
       (P.acceptable g = false ∨ offending σ r g ≠ [])) ∨
    (rq.method = .POST ∧ ∃ g b, rq.body = .rdf g ∧
       (P.acceptable (g.map (resolveTriple P b)) = false ∨
        (g.map (resolveTriple P b)).any (containmentShape b) = true)))

/-- 4.2.1.6: "LDP servers MUST publish any constraints on LDP clients' ability to create or
update LDPRs, by adding a Link header with an appropriate context URI, a link relation of
http://www.w3.org/ns/ldp#constrainedBy, and a target URI identifying a set of constraints, to
all responses to requests that fail due to violation of those constraints ... unless the
response is otherwise constrained, the default (the effective request URI) SHOULD be used":
every 4xx answer to a request that violates a constraint (`FailsByConstraint`) carries the
link to the constraints document, with the effective request URI as context. -/
def c4_2_1_6 (P : Policy) (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  FailsByConstraint P σ rq → Is4xx rs →
  ∃ l ∈ rs.links, l.target = P.constraints ∧ l.rel = V.constrainedBy ∧ l.context = some rq.uri

/-- 4.2.1.6, "For example, a server that refuses resource creation requests via HTTP PUT,
POST, or PATCH would return this Link header on its 4xx responses to such requests. The same
Link header MAY be provided on other responses": the stronger behaviour of the reference
server (the link on every 4xx answer to POST, PUT, PATCH), which the earlier translation used
as the clause itself (review NDW-16). -/
def c4_2_1_6_all4xx (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) →
  (rq.method = .POST ∨ rq.method = .PUT ∨ rq.method = .PATCH) → Is4xx rs →
  ∃ l ∈ rs.links, l.rel = V.constrainedBy ∧ l.context = some rq.uri

/-- 4.2.2.1: "LDP servers MUST support the HTTP GET method for LDPRs": a GET to an LDPR is
answered by a representation or by a content-negotiation failure, not by 405. -/
def c4_2_2_1 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → rq.method = .GET → rs.status = 200 ∨ rs.status = 406

/-- The headers of 4.2.8: `Allow`; `Accept-Post` iff POST is allowed (5.2.3.13, 7.1.2);
`Accept-Patch` if PATCH is allowed (4.2.7.1). -/
def OptionsHeaders (rs : Resp) : Prop :=
  rs.allow ≠ [] ∧ (Method.POST ∈ rs.allow → rs.acceptPost.isSome) ∧
  (Method.PATCH ∈ rs.allow → rs.acceptPatch.isSome)

/-- 4.2.2.2: "LDP servers MUST support the HTTP response headers defined in section 4.2.8 HTTP
OPTIONS for the HTTP GET method." -/
def c4_2_2_2 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → rq.method = .GET → OptionsHeaders rs

/-- The new state keeps the same resources (no creation, no deletion). -/
def SameUris (σ σ' : Server) : Prop := σ'.res.map (·.uri) = σ.res.map (·.uri)

/-- 4.2.4.1 (replacement): "If a HTTP PUT is accepted on an existing resource, LDP servers
MUST replace the entire persistent state of the identified resource with the entity
representation in the body of the request."  For an RDF source and a PUT with RDF entity `g`
(resolved against the request URI), accepted with a 2xx status: every triple that is not
LDP-server-managed (so that the server may keep or ignore the managed ones: "MAY ignore
LDP-server-managed properties") is in the new stored state iff it is in the entity. -/
def c4_2_1_PutReplace (P : Policy) (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r r', Hosted σ rq r → σ'.get? rq.uri = some r' → rq.method = .PUT → Is2xx rs →
  ∀ g, rq.body = .rdf g → r.model ≠ .nonRdfSource →
    ∀ t, managedShape σ r t = false →
      (t ∈ r'.graph ↔ t ∈ g.map (resolveTriple P r.uri))

/-- 4.2.4.3: "If an otherwise valid HTTP PUT request is received that attempts to change
properties the server does not allow clients to modify, LDP servers MUST fail the request by
responding with a 4xx range status code (typically 409 Conflict)": here, the LDP-server-managed
triples (containment, membership): a PUT whose entity adds a managed triple (`t ∈ g`,
`managedShape`, `t ∉ managedNow`) or removes one (`t ∈ managedNow`, `t ∉ g`) fails with a 4xx
status (409 when PUT is supported, 405 when it is not) and leaves the state unchanged
(provided the media type is acceptable). -/
def c4_2_4_3 (P : Policy) (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r, Hosted σ rq r → rq.method = .PUT → ∀ g, rq.body = .rdf g →
  r.model ≠ .nonRdfSource → (rq.contentType.getD turtle) ∈ [turtle, jsonld] →
  (∃ t ∈ g.map (resolveTriple P r.uri),
      (managedShape σ r t = true ∧ t ∉ managedNow σ r) ∨
      (t ∈ managedNow σ r ∧ t ∉ g.map (resolveTriple P r.uri))) →
  Is4xx rs ∧ σ' = σ

/-- 4.2.4.4: "If an otherwise valid HTTP PUT request is received that contains properties the
server chooses not to persist, e.g. unknown content, LDP servers MUST respond with an
appropriate 4xx range status code": content rejected by the server's own constraint
(`Policy.acceptable`) is refused with 4xx and no change. -/
def c4_2_4_4 (P : Policy) (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r, Hosted σ rq r → rq.method = .PUT → ∀ g, rq.body = .rdf g →
  r.model ≠ .nonRdfSource → (rq.contentType.getD turtle) ∈ [turtle, jsonld] →
  P.acceptable (g.map (resolveTriple P r.uri)) = false → Is4xx rs ∧ σ' = σ

/-- 4.2.4.5 (first MUST): "LDP servers MUST respond with status code 412 (Condition Failed)
if ETags fail to match when there are no other errors with the request": `Valid` stands for
"no other errors" (acceptable content, unchanged managed triples, well-formed container). -/
def c4_2_4_5a (P : Policy) (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r, Hosted σ rq r → rq.method = .PUT → ∀ g, rq.body = .rdf g →
  r.model ≠ .nonRdfSource → (rq.contentType.getD turtle) ∈ [turtle, jsonld] →
  (∀ e, rq.ifMatch = some e → e ≠ r.etag) → rq.ifMatch.isSome →
  (let tg := g.map (resolveTriple P r.uri)
   P.acceptable tg = true ∧
   Graph.eqvB (tg.filter (managedShape σ r)) (managedNow σ r) = true ∧
   containerWf r.model r.uri (putGraph σ r tg) = true) →
  rs.status ≠ 405 → rs.status = 412 ∧ σ' = σ

/-- 4.2.4.5 (second MUST): "LDP servers that require conditional requests MUST respond with
status code 428 (Precondition Required) when the absence of a precondition is the only reason
for rejecting the request." -/
def c4_2_4_5b (P : Policy) (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r, Hosted σ rq r → rq.method = .PUT → ∀ g, rq.body = .rdf g →
  r.model ≠ .nonRdfSource → (rq.contentType.getD turtle) ∈ [turtle, jsonld] →
  P.requireIfMatch = true → rq.ifMatch = none →
  (let tg := g.map (resolveTriple P r.uri)
   P.acceptable tg = true ∧
   Graph.eqvB (tg.filter (managedShape σ r)) (managedNow σ r) = true ∧
   containerWf r.model r.uri (putGraph σ r tg) = true) →
  rs.status ≠ 405 → rs.status = 428 ∧ σ' = σ

/-- 4.2.6.1: "LDP servers MUST support the HTTP HEAD method": a HEAD to an LDPR is answered
like a GET (a success or a content-negotiation failure), never with 405. -/
def c4_2_6_1 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → rq.method = .HEAD → rs.status = 200 ∨ rs.status = 406

/-- The notes of 4.2.6 ("HTTP generally requires that HEAD responses include the same headers
as GET responses") and 5.2.6 ("HTTP recommends ..."), i.e. RFC 7231 4.3.2, "The server SHOULD
send the same header fields in response to a HEAD request as it would have sent if the request
had been a GET": the HEAD response has the status and all headers of the GET response and no
entity.  A SHOULD of HTTP restated in notes, not an LDP MUST (review NDW-15); the earlier
translation had it as the content of `c4_2_6_1`. -/
def c4_2_6_sameHeaders (σ : Server) (rqGet rqHead : Req) (rsGet rsHead : Resp) : Prop :=
  rqGet.method = .GET → rqHead = { rqGet with method := .HEAD } →
  rsHead = { rsGet with graph := none, nrBody := none }

/-- 4.2.7.1: "LDP servers that support PATCH MUST include an Accept-Patch HTTP response header
on HTTP OPTIONS requests, listing patch document media type(s) supported by the server." -/
def c4_2_7_1 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → rq.method = .OPTIONS → Method.PATCH ∈ rs.allow → rs.acceptPatch.isSome

/-- 4.2.8.1: "LDP servers MUST support the HTTP OPTIONS method." -/
def c4_2_8_1 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → rq.method = .OPTIONS → Is2xx rs

/-- 4.2.8.2: "LDP servers MUST indicate their support for HTTP Methods by responding to a HTTP
OPTIONS request on the LDPR's URL with the HTTP Method tokens in the HTTP response header
Allow": the `Allow` header lists exactly the methods the resource answers (a method is
refused with 405 iff it is not listed). -/
def c4_2_8_2 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → rq.method = .OPTIONS → rs.allow ≠ [] ∧
  (∀ m, m ∈ rs.allow → m = .GET ∨ m = .HEAD ∨ m = .OPTIONS ∨ m = .POST ∨ m = .PUT ∨
    m = .PATCH ∨ m = .DELETE)

/-- 4.2.8.2 as a consistency statement: a request is answered 405 iff its method is not in
the `Allow` header of the response. -/
def c4_2_8_2' (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → (rs.status = 405 ↔ rq.method ∉ rs.allow)

/-! ## 4.3 RDF Source -/

/-- 4.3.1.1: "Each LDP RDF Source MUST also be a conforming LDP Resource": every model that
is an RS carries the `ldp:Resource` type link. -/
def c4_3_1_1 : Prop := ∀ m : Model, m.isRS = true → V.Resource ∈ m.typeLinks

/-- 4.3.1.2: "LDP-RSs representations SHOULD have at least one rdf:type set explicitly." -/
def c4_3_1_2 (g : Graph) (u : String) : Prop :=
  ∃ t ∈ g, t.s = .iri u ∧ t.p = V.rdfType

/-- 4.3.1.4: "LDP servers MUST provide an RDF representation for LDP-RSs": a GET with no
`Accept` header to an RS is answered with an RDF graph. -/
def c4_3_1_4 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r, Hosted σ rq r → r.model.isRS = true → rq.method = .GET → rq.accept = none →
  rs.status = 200 ∧ rs.graph.isSome

/-- 4.3.1.10: "LDP servers MUST NOT require LDP clients to implement inferencing in order to
recognize the subset of content defined by LDP ... all content defined by LDP must be
explicitly represented": in the unhinted representation of an LDP-RS, its stored triples
(for a container: with its containment triples) and the membership triples in which it is the
membership resource are explicit; a container's own membership triples are explicit in its
representation when the server counts them as part of the container's state
(`Policy.membersInContainer`; Section 2 leaves this open, review NDW-5). -/
def c4_3_1_10 (P : Policy) (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r, Hosted σ rq r → r.model.isRS = true → rq.method = .GET → rq.prefer = none →
  ∀ g, rs.graph = some g → (∀ t ∈ r.graph, t ∈ g) ∧ (∀ t ∈ memberTriplesFor σ r.uri, t ∈ g) ∧
    (r.model.isContainer = true → P.membersInContainer = true → ∀ t ∈ r.members, t ∈ g)

/-- 4.3.1.11: "A LDP client MUST preserve all triples retrieved from a LDP-RS using HTTP GET
that it doesn't change whether it understands the predicates or not, when its intent is to
perform an update using HTTP PUT": the graph `put` the client sends contains every triple of
the graph `got` it retrieved, except those it deliberately changed (`changed`). -/
def c4_3_1_11 (got changed put : Graph) : Prop := ∀ t ∈ got, t ∉ changed → t ∈ put

/-- 4.3.2.1: "LDP servers MUST respond with a Turtle representation of the requested LDP-RS
when the request includes an Accept header specifying text/turtle, unless HTTP content
negotiation requires a different outcome": when Turtle has the highest quality of the media
types the server supports (a tie included, per the note), a successful GET is Turtle. -/
def c4_3_2_1 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r a, Hosted σ rq r → r.model.isRS = true → rq.method = .GET → rq.accept = some a →
  qOf a turtle > 0 → qOf a turtle ≥ qOf a jsonld → rs.contentType = some turtle

/-- 4.3.2.2: "LDP servers SHOULD respond with a text/turtle representation of the requested
LDP-RS whenever the Accept request header is absent." -/
def c4_3_2_2 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r, Hosted σ rq r → r.model.isRS = true → rq.method = .GET → rq.accept = none →
  rs.contentType = some turtle

/-- 4.3.2.3: "LDP servers MUST respond with a application/ld+json representation of the
requested LDP-RS when the request includes an Accept header, unless content negotiation or
Turtle support requires a different outcome": when JSON-LD has a strictly higher quality than
Turtle. -/
def c4_3_2_3 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r a, Hosted σ rq r → r.model.isRS = true → rq.method = .GET → rq.accept = some a →
  qOf a jsonld > qOf a turtle → rs.contentType = some jsonld

/-! ## 4.4 Non-RDF Source -/

/-- 4.4.1.1: "Each LDP Non-RDF Source MUST also be a conforming LDP Resource." -/
def c4_4_1_1 : Prop := V.Resource ∈ Model.nonRdfSource.typeLinks

/-- 4.4.1.2: "LDP servers exposing an LDP Non-RDF Source MAY advertise this by exposing a HTTP
Link header with a target URI of http://www.w3.org/ns/ldp#NonRDFSource" (the server
advertises it). -/
def c4_4_1_2 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r, Hosted σ rq r → r.model = .nonRdfSource → HasTypeLink rs V.NonRDFSource

/-! ## 5.2 Container -/

/-- 5.2.1.1: "Each Linked Data Platform Container MUST also be a conforming Linked Data
Platform RDF Source." -/
def c5_2_1_1 : Prop := ∀ m : Model, m.isContainer = true → m.cls.isA .rdfSource = true

/-- 5.2.1.3: "LDPC representations SHOULD NOT use RDF container types rdf:Bag, rdf:Seq or
rdf:List." -/
def c5_2_1_3 (g : Graph) : Prop :=
  ∀ t ∈ g, t.p = V.rdfType → t.o ≠ .iri V.rdfBag ∧ t.o ≠ .iri V.rdfSeq ∧ t.o ≠ .iri V.rdfList

/-- 5.2.1.4: "LDP servers exposing LDPCs MUST advertise their LDP support by exposing a HTTP
Link header with a target URI matching the type of container ... in all responses to
requests made to the LDPC's HTTP Request-URI." -/
def c5_2_1_4 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r, Hosted σ rq r → r.model.isContainer = true → HasTypeLink rs r.model.cls.iri

/-- 5.2.1.5: "LDP servers SHOULD respect all of a client's LDP-defined hints": for a GET with
only an `include` hint naming the minimal-container portion alone, the representation is
exactly the stored triples of the container without its containment triples (no containment
triple, no membership triple). -/
def c5_2_1_5 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r h, Hosted σ rq r → r.model.isContainer = true → rq.method = .GET →
  rq.prefer = some h → h.retRep = true → h.inc = some [V.PreferMinimalContainer] →
  h.exc = none → rs.status = 200 →
  rs.graph = some (r.graph.filter (fun x => !containmentShape r.uri x))

/-- 5.2.3.1: "If the resource was created successfully, LDP servers MUST respond with status
code 201 (Created) and the Location header set to the new resource's URL. Clients shall not
expect any representation in the response entity body on a 201 (Created) response." -/
def c5_2_3_1 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → ∀ r u, Hosted σ rq r → σ.get? u = none →
  (∃ x, σ'.get? u = some x ∧ x.parent = some rq.uri) →
  rs.status = 201 ∧ rs.location = some u ∧ rs.graph = none ∧ rs.nrBody = none

/-- 5.2.3.2: "When a successful HTTP POST request to a LDPC results in the creation of a LDPR, a
containment triple MUST be added to the state of the LDPC whose subject is the LDPC URI,
whose predicate is ldp:contains and whose object is the URI for the newly created document
(LDPR). ... The newly created LDPR appears as a contained resource of the LDPC until the newly
created document is deleted or removed by other methods." -/
def c5_2_3_2 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → ∀ r u, Hosted σ rq r → rs.status = 201 → rs.location = some u →
  ∃ c' x, σ'.get? rq.uri = some c' ∧ tri rq.uri V.contains u ∈ c'.graph ∧
    σ'.get? u = some x ∧ x.parent = some rq.uri

/-- 5.2.3.4: "LDP servers that successfully create a resource from a RDF representation in the
request entity body MUST honor the client's requested interaction model(s). If any requested
interaction model cannot be honored, the server MUST fail the request."  A successful creation
from an RDF entity gives a resource that is of every requested class; and a request whose
requested models are not all classes of one model is not answered with 201. -/
def c5_2_3_4 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → (∃ g, rq.body = .rdf g) → ∀ r u, Hosted σ rq r → rs.status = 201 →
  rs.location = some u → ∃ x, σ'.get? u = some x ∧ ∀ k ∈ reqTypes rq, x.model.cls.isA k = true

/-- 5.2.3.4, second part: if the requested interaction models cannot all be honoured (no model
is a subclass of all requested classes), the request fails. -/
def c5_2_3_4' (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → (∃ g, rq.body = .rdf g) → (∃ r, Hosted σ rq r) →
  resolveModel (reqTypes rq) true = none → rs.status ≠ 201

/-- 5.2.3.4, third part: "If the request header specifies a LDPR interaction model, then the
server MUST handle subsequent requests to the newly created resource's URI as if it is a LDPR
... If the request header specifies a LDPC interaction model, then the server MUST handle
subsequent requests ... as if it is a LDPC."  The model of the created resource: an RDF source
if at least one class was requested and only LDPR classes were (when no class is requested, "this
specification does not constrain the server's behavior"), a container if a container class was
requested, exactly the requested Basic / Indirect Container (a requested Direct Container
gives a Direct or, if also requested, an Indirect one). -/
def c5_2_3_4'' (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → (∃ g, rq.body = .rdf g) → ∀ r u, Hosted σ rq r → rs.status = 201 →
  rs.location = some u →
  ∃ x, σ'.get? u = some x ∧
    (reqTypes rq ≠ [] →
      (∀ k ∈ reqTypes rq, k = .resource ∨ k = .rdfSource ∨ k = .nonRdfSource) → x.model = .rdfSource) ∧
    ((∃ k ∈ reqTypes rq, k = .container ∨ k = .basic ∨ k = .direct ∨ k = .indirect) →
       x.model.isContainer = true) ∧
    (LdpClass.basic ∈ reqTypes rq → x.model = .basic) ∧
    (LdpClass.direct ∈ reqTypes rq → x.model = .direct ∨ x.model = .indirect) ∧
    (LdpClass.indirect ∈ reqTypes rq → x.model = .indirect)

/-- 5.2.3.5: "LDP servers that allow creation of LDP-RSs via POST MUST allow clients to create
new members by enclosing a request entity body with a Content-Type request header whose value
is text/turtle": a POST with a Turtle entity is not refused as an unsupported media type
(415) when the server accepts Turtle on POST. -/
def c5_2_3_5 (P : Policy) (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  turtle ∈ P.acceptPost → rq.method = .POST → (∃ g, rq.body = .rdf g) →
  rq.contentType = some turtle → rs.status ≠ 415

/-- 5.2.3.14: the same for `application/ld+json`. -/
def c5_2_3_14 (P : Policy) (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  jsonld ∈ P.acceptPost → rq.method = .POST → (∃ g, rq.body = .rdf g) →
  rq.contentType = some jsonld → rs.status ≠ 415

/-- 5.2.3.7: "LDP servers creating a LDP-RS via POST MUST interpret the null relative URI for
the subject of triples in the LDP-RS representation in the request entity body as identifying
the entity in the request body.  Commonly, that entity is the model for the 'to be created'
LDPR, so triples whose subject is the null relative URI result in triples in the created
resource whose subject is the created resource." -/
def c5_2_3_7 (P : Policy) (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → ∀ r u g, Hosted σ rq r → rs.status = 201 → rs.location = some u →
  rq.body = .rdf g → ∀ t ∈ g, t.s = .rel .null →
    ∃ x, σ'.get? u = some x ∧ ⟨.iri u, t.p, resolveTerm P u t.o⟩ ∈ x.graph

/-- 5.2.3.11: "LDP servers that allow member creation via POST SHOULD NOT re-use URIs": the
URI of a created resource has never been assigned before, and every URI assigned stays
recorded. -/
def c5_2_3_11 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → ∀ r u, Hosted σ rq r → rs.status = 201 → rs.location = some u →
  u ∉ σ.used ∧ (∀ v, v ∈ σ.used → v ∈ σ'.used)

/-- 5.2.3.12: "Upon successful creation of an LDP-NR ..., LDP servers MAY create an associated
LDP-RS to contain data about the newly created LDP-NR.  If a LDP server creates this
associated LDP-RS, it MUST indicate its location in the response by adding a HTTP Link header
with a context URI identifying the newly created LDP-NR (instead of the effective request
URI), a link relation value of describedby, and a target URI identifying the associated LDP-RS
resource." -/
def c5_2_3_12 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → ∀ r u x a, Hosted σ rq r → rs.status = 201 → rs.location = some u →
  σ'.get? u = some x → x.describedBy = some a →
  (⟨a, "describedby", some u⟩ : Link) ∈ rs.links

/-- 5.2.3.13: "LDP servers that support POST MUST include an Accept-Post response header on
HTTP OPTIONS responses, listing POST request media type(s) supported by the server." -/
def c5_2_3_13 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → rq.method = .OPTIONS → Method.POST ∈ rs.allow → rs.acceptPost.isSome

/-- 5.2.4.2: "LDP servers that allow LDPR creation via PUT SHOULD NOT re-use URIs": a PUT
that creates a resource (none at the request URI before, one after) uses a URI never assigned
before; every assigned URI stays recorded; a PUT to an existing resource neither adds nor
removes resources. -/
def c5_2_4_2 (σ σ' : Server) (rq : Req) : Prop :=
  rq.method = .PUT →
  (σ.get? rq.uri = none → (σ'.get? rq.uri).isSome → rq.uri ∉ σ.used) ∧
  (∀ v, v ∈ σ.used → v ∈ σ'.used) ∧
  ((σ.get? rq.uri).isSome → SameUris σ σ' ∧ σ'.used = σ.used)

/-- 5.2.5.1: "When a contained LDPR is deleted, the LDPC server MUST also remove the
corresponding containment triple, which has the effect of removing the deleted LDPR from the
containing LDPC." -/
def c5_2_5_1 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .DELETE → Is2xx rs → ∀ r pc, σ.get? rq.uri = some r → r.parent = some pc →
  ∀ c', σ'.get? pc = some c' → tri pc V.contains rq.uri ∉ c'.graph

/-- 5.2.5.2: "When a contained LDPR is deleted, and the LDPC server created an associated
LDP-RS (see the LDPC POST section), the LDPC server MUST also delete the associated LDP-RS it
created." -/
def c5_2_5_2 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .DELETE → Is2xx rs → ∀ r a, σ.get? rq.uri = some r → r.describedBy = some a →
  σ'.get? a = none

/-- 5.2.8.1: "When responding to requests whose request-URI is a LDP-NR with an associated
LDP-RS, a LDPC server MUST provide the same HTTP Link response header as is required in the
create response." -/
def c5_2_8_1 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r a, Hosted σ rq r → r.describedBy = some a →
  (⟨a, "describedby", some rq.uri⟩ : Link) ∈ rs.links

/-! ## 5.3, 5.4, 5.5: Basic, Direct and Indirect Containers -/

/-- 5.3.1.1 / 5.4.1.1 / 5.5.1.1: a Basic Container and a Direct Container are LDPCs, an
Indirect Container is a Direct Container. -/
def c5_x_1_1 : Prop :=
  LdpClass.basic.isA .container = true ∧ LdpClass.direct.isA .container = true ∧
  LdpClass.indirect.isA .direct = true ∧ LdpClass.indirect.isA .container = true

/-- 5.4.1.3: "Each LDP Direct Container representation MUST contain exactly one triple whose
subject is the LDPC URI, whose predicate is the ldp:membershipResource, and whose object is the
LDPC's membership-constant-URI." -/
def c5_4_1_3 (g : Graph) (c : String) : Prop :=
  ∃ m, objs g c V.membershipResource = [.iri m]

/-- 5.4.1.4: "Each LDP Direct Container representation MUST contain exactly one triple whose
subject is the LDPC URI, and whose predicate is either ldp:hasMemberRelation or
ldp:isMemberOfRelation." -/
def c5_4_1_4 (g : Graph) (c : String) : Prop :=
  (∃ r, (objs g c V.hasMemberRelation = [.iri r] ∧ objs g c V.isMemberOfRelation = []) ∨
        (objs g c V.hasMemberRelation = [] ∧ objs g c V.isMemberOfRelation = [.iri r]))

/-- 5.4.1.4.1: a Direct Container whose membership triple pattern is
( membership-constant-URI , membership-predicate , member-derived-URI ) "MUST contain exactly
one triple whose subject is the LDPC URI, whose predicate is ldp:hasMemberRelation, and whose
object is the URI of membership-predicate." -/
def c5_4_1_4_1 (g : Graph) (c p : String) : Prop :=
  objs g c V.hasMemberRelation = [.iri p]

/-- 5.4.1.4.2: the same for the pattern ( member-derived-URI , membership-predicate ,
membership-constant-URI ) and `ldp:isMemberOfRelation`. -/
def c5_4_1_4_2 (g : Graph) (c p : String) : Prop :=
  objs g c V.isMemberOfRelation = [.iri p]

/-- 5.4.1.5: "LDP Direct Containers MUST behave as if they have a ( LDPC URI,
ldp:insertedContentRelation , ldp:MemberSubject ) triple": the member-derived URI of a created
document is the URI assigned to it. -/
def c5_4_1_5 (cf : Config) (u : String) (g : Graph) : Prop :=
  cf.icr = V.MemberSubject → memberDerived cf u g = some u

/-- 5.5.1.2: "LDP Indirect Containers MUST contain exactly one triple whose subject is the LDPC
URI, whose predicate is ldp:insertedContentRelation, and whose object ICR describes how the
member-derived-URI in the container's membership triples is chosen." -/
def c5_5_1_2 (g : Graph) (c : String) : Prop :=
  ∃ i, objs g c V.insertedContentRelation = [.iri i]

/-- 5.4.2.1: "When a successful HTTP POST request to a LDPC results in the creation of a LDPR,
the LDPC MUST update its membership triples to reflect that addition, and the resulting
membership triple MUST be consistent with any LDP-defined predicates it exposes."  For a
container with configuration `cf` and a creation of `u` whose member-derived URI is `m`:
the triple `cf.triple m` is among the container's membership triples after the POST, and it
has the shape of `cf` (the predicate of `ldp:hasMemberRelation` / `ldp:isMemberOfRelation`
and the `ldp:membershipResource`, in the position the pattern prescribes). -/
def c5_4_2_1 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → ∀ c u x cf m, σ.get? rq.uri = some c → rs.status = 201 →
  rs.location = some u → σ'.get? u = some x → c.cfg = some cf → x.memberUri = some m →
  ∃ c', σ'.get? rq.uri = some c' ∧ cf.triple m ∈ c'.members ∧ cf.shape (cf.triple m) = true

/-- 5.4.3.1: "When a LDPR identified by the object of a membership triple which was originally
created by the LDP-DC is deleted, the LDPC server MUST also remove the corresponding
membership triple." -/
def c5_4_3_1 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .DELETE → Is2xx rs → ∀ r c cf, σ.get? rq.uri = some r → r.parent = some c →
  r.memberUri = some rq.uri →
  ∀ c', σ.get? c = some c' → c'.cfg = some cf → c'.model = .direct →
  ∀ c'', σ'.get? c = some c'' → cf.triple rq.uri ∉ c''.members

/-- 5.5.2.1: "LDPCs whose ldp:insertedContentRelation triple has an object other than
ldp:MemberSubject and that create new resources MUST add a triple to the container whose
subject is the container's URI, whose predicate is ldp:contains, and whose object is the newly
created resource's URI." (Not a different statement from 5.2.3.2 for the state, but it is the
case 5.2.3.2 does not rule out being read as membership-only.) -/
def c5_5_2_1 (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → ∀ c u cf, σ.get? rq.uri = some c → rs.status = 201 → rs.location = some u →
  c.cfg = some cf → cf.icr ≠ V.MemberSubject →
  ∃ c', σ'.get? rq.uri = some c' ∧ tri rq.uri V.contains u ∈ c'.graph

/-! ## 7 HTTP header definitions -/

/-- 7.1.2: "The presence of the Accept-Post header in response to any method is an implicit
indication that POST is allowed on the resource identified by the Request-URI" and "The
Accept-Post HTTP header SHOULD appear in the OPTIONS response for any resource that supports
the use of the POST method." -/
def c7_1_2 (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  (∃ r, Hosted σ rq r) → (rs.acceptPost.isSome ↔ Method.POST ∈ rs.allow)

/-! ## Clauses added in the completion pass (December 2026) -/

/-- 4.2.1.5, second case: "and to the URI of the created resource when the request results in
the creation of a new resource", for a creation by PUT (4.2.4.6): the request URI is not
hosted before, the answer is 201, and the base URI and `Location` are the request URI. -/
def c4_2_1_5_put (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .PUT → σ.get? rq.uri = none → rs.status = 201 →
  rs.baseUri = some rq.uri ∧ rs.location = some rq.uri

/-- 4.2.4.3, second sentence: "LDP servers SHOULD provide a corresponding response body
containing information about which properties could not be persisted": a PUT refused with 409
whose RDF entity adds or removes LDP-server-managed triples names every such triple in the
response body (`Resp.problem`). -/
def c4_2_4_3_body (P : Policy) (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r g, Hosted σ rq r → rq.method = .PUT → rq.body = .rdf g → rs.status = 409 →
  let tg := g.map (resolveTriple P r.uri)
  ∀ t, ((t ∈ tg ∧ managedShape σ r t = true ∧ t ∉ managedNow σ r) ∨
        (t ∈ managedNow σ r ∧ t ∉ tg)) → t ∈ rs.problem

/-- 4.2.4.4, second sentence (the same SHOULD): a PUT refused with 409 whose content the
server's constraint does not accept reports the content in the body; since the constraint is a
parameter on whole graphs, the whole resolved entity is reported. -/
def c4_2_4_4_body (P : Policy) (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r g, Hosted σ rq r → rq.method = .PUT → rq.body = .rdf g → rs.status = 409 →
  P.acceptable (g.map (resolveTriple P r.uri)) = false →
  ∀ t ∈ g.map (resolveTriple P r.uri), t ∈ rs.problem

/-- 4.2.4.5, second sentence: "LDP servers SHOULD require the HTTP If-Match header and HTTP
ETags to detect collisions": a server that requires them (`Policy.requireIfMatch`) never
accepts a PUT or PATCH without `If-Match`, and such a request changes nothing. -/
def c4_2_4_5_require (P : Policy) (σ σ' : Server) (rq : Req) (rs : Resp) : Prop :=
  P.requireIfMatch = true → (∃ r, Hosted σ rq r) → (rq.method = .PUT ∨ rq.method = .PATCH) →
  rq.ifMatch = none → ¬ Is2xx rs ∧ σ' = σ

/-- 7.2.2.1 to 7.2.2.4: the portions a `Prefer: return=representation` hint asks for, when it
is not conflicting (only `include` or only `omit`, 7.2.2.3) and names at least one of the
defined URIs (other URIs have no meaning, 7.2.2.4): `include` keeps the named portions, `omit`
keeps the others.  `none`: no LDP-defined hint to respect. -/
def HintKeep (h : Hints) : Option (Portion → Bool) :=
  if h.retRep = false then none
  else
    match h.inc, h.exc with
    | some i, none =>
      let ps := i.filterMap Portion.ofIri
      if ps.isEmpty then none else some (fun p => decide (p ∈ ps))
    | none, some o =>
      let ps := o.filterMap Portion.ofIri
      if ps.isEmpty then none else some (fun p => decide (p ∉ ps))
    | _, _ => none

/-- 5.2.1.5: "LDP servers SHOULD respect all of a client's LDP-defined hints, for example
which subsets of LDP-defined state the client is interested in processing, to influence the
set of triples returned in representations of a LDPC", for every non-conflicting hint: the
representation contains every triple of the kept portions (containment triples, the other
stored triples = minimal-container triples, the container's membership triples) and nothing
from a dropped portion, except that when the membership portion is kept the server may add
triples about the members and the membership resource (6.3.2). -/
def c5_2_1_5_all (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  ∀ r h keep g, Hosted σ rq r → r.model.isContainer = true → rq.method = .GET →
  rq.prefer = some h → HintKeep h = some keep → rs.graph = some g →
  (keep .containment = true → ∀ t ∈ r.graph, containmentShape r.uri t = true → t ∈ g) ∧
  (keep .minimal = true → ∀ t ∈ r.graph, containmentShape r.uri t = false → t ∈ g) ∧
  (keep .membership = true → ∀ t ∈ r.members, t ∈ g) ∧
  (∀ t ∈ g, (keep .containment = true ∧ t ∈ r.graph ∧ containmentShape r.uri t = true) ∨
            (keep .minimal = true ∧ t ∈ r.graph ∧ containmentShape r.uri t = false) ∨
            keep .membership = true)

/-- 5.2.3.6: "LDP servers SHOULD use the Content-Type request header to determine the request
representation's format when the request has an entity body": a successful creation by POST
from an RDF entity had an RDF media type the server accepts (or none, read as Turtle, 6.2.6);
from a non-RDF entity, a stated media type the server accepts for LDP-NRs. -/
def c5_2_3_6 (P : Policy) (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → (∃ r, Hosted σ rq r) → rs.status = 201 →
  (∀ g ct, rq.body = .rdf g → rq.contentType = some ct → ct ∈ P.acceptPost) ∧
  (∀ d, rq.body = .raw d → ∃ ct, rq.contentType = some ct ∧ ct ∈ P.acceptNr)

/-- 5.2.3.4, note: "LDP assumes that the interaction model of a resource is fixed when the
resource is created": every resource hosted before and after a request keeps its model. -/
def c5_2_3_4_fixed (σ σ' : Server) : Prop :=
  ∀ u r r', σ.get? u = some r → σ'.get? u = some r' → r'.model = r.model

/-- 5.5.1.2: "indirect container member creation is only well-defined by LDP when the document
supplied by the client as input to the create request has an RDF media type": a POST of a
non-RDF entity to a container whose `ldp:insertedContentRelation` is not `ldp:MemberSubject`
does not create a member. -/
def c5_5_1_2_rdfOnly (σ : Server) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → ∀ c cf d, σ.get? rq.uri = some c → c.cfg = some cf →
  cf.icr ≠ V.MemberSubject → rq.body = .raw d → rs.status ≠ 201

end Owl2Verify.SemWeb.Full.Ldp
