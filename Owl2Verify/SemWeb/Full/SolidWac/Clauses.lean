import Owl2Verify.SemWeb.Full.SolidWac.Server
/-!
  Owl2Verify.SemWeb.Full.SolidWac.Clauses

  One `Prop`-valued predicate per normative requirement with formal content, of WAC (names
  `wac_<id>`) and of the Solid Protocol (names `sp_<id>`), where `<id>` is the fragment
  identifier the document gives the requirement (`#server-link-acl` and so on).  Each
  predicate speaks about ANY server transition: a state `st`, a request `rq`, the response
  `rs` and the next state `st'` (or about a state alone).  `Proofs` shows which of them the
  reference server `serve` satisfies.

  Common hypotheses: `InScope st rq` (the request is not redirected to https and its target is
  in a storage of the server), and `Authorized env st rq ns` (WAC evaluation grants the
  requirements `ns`).
-/

set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.SolidWac

/-- Status class 2xx. -/
def Is2xx (rs : Resp) : Prop := 200 ≤ rs.status ∧ rs.status < 300

/-- The request is in scope: not over `http`, target in a storage. -/
def InScope (st : St) (rq : Req) : Prop := rq.insecure = false ∧ (st.storageOf rq.uri).isSome = true

/-- The request context. -/
def Req.ctx (rq : Req) : Ctx := ⟨rq.agent, rq.origin⟩

/-- WAC evaluation grants the requirements. -/
def Authorized (env : Env) (st : St) (rq : Req) (ns : List Need) : Prop :=
  authorized env st.aclStore rq.ctx ns = true

/-- One requirement is granted. -/
def Granted (env : Env) (st : St) (rq : Req) (n : Need) : Prop :=
  needGranted env st.aclStore rq.ctx n = true

/-! ## Web Access Control -/

/-- WAC 3.1 #server-link-acl: "the server MUST advertise the ACL resource that is associated
with a resource by responding to an HTTP request including a Link header with the rel value of
acl ... and the ACL resource as link target" (for a server that wants to enable discovery). -/
def wac_server_link_acl (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.uri.aux = none →
  ∃ a, st.aclStore.aclOf rq.uri = some a ∧ ("acl", a.str) ∈ rs.links

/-- WAC 3.1 #server-resource-acl-max: "Servers MUST NOT directly associate more than one ACL
resource to a resource": at most one `acl` link in a response. -/
def wac_server_resource_acl_max (rs : Resp) : Prop :=
  (rs.links.filter (fun l => l.1 == "acl")).length ≤ 1

/-- WAC 3.1 #client-link-acl, #client-acl-uri (clients): the ACL resource a client discovers is
the target of the `acl` link of a response, never computed from the resource URI. -/
def clientDiscoverAcl (rs : Resp) : Option String :=
  (rs.links.find? (fun l => l.1 == "acl")).map (·.2)

/-- WAC 3.2 #server-get-acl-turtle: "Servers MUST accept an HTTP GET and HEAD request targeting
an ACL resource when the value of the Accept header requests a representation in text/turtle":
neither 405 nor 406. -/
def wac_server_get_acl_turtle (st : St) (rq : Req) (rs : Resp) : Prop :=
  (rq.method = .GET ∨ rq.method = .HEAD) → rq.uri.aux = some .acl →
  "text/turtle" ∈ rq.accept → rs.status ≠ 405 ∧ rs.status ≠ 406

/-- WAC 3.2 #server-acl-without-representation: a server that wants `r` to inherit does not
have a representation for `r`'s ACL resource (`InheritNoRep`, in `Wac`).  For the reference
server the wish is exactly the absence of a representation. -/
def wac_server_acl_without_representation (st : St) : Prop :=
  InheritNoRep st.aclStore (fun r => (st.auxGet? r.acl).isNone)

/-- WAC 3.2 #server-get-acl-without-representation: "When an authorized HTTP GET or HEAD request
targets an ACL resource without an existing representation, the server MUST respond with the
404 status code". -/
def wac_server_get_acl_without_representation (env : Env) (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → (rq.method = .GET ∨ rq.method = .HEAD) → rq.uri.aux = some .acl →
  st.auxGet? rq.uri = none → Authorized env st rq (opNeeds (.control rq.uri.subject)) →
  rs.status = 404

/-- WAC 3.2 #server-root-container-acl: "When an authorized HTTP GET or HEAD request targets root
container's ACL resource, the server MUST respond with a representation" (status 200, with
content for GET; acceptable media type assumed). -/
def wac_server_root_container_acl (env : Env) (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → (rq.method = .GET ∨ rq.method = .HEAD) → rq.uri.aux = some .acl →
  rq.uri.subject ∈ st.storages → rq.accept = [] →
  Authorized env st rq (opNeeds (.control rq.uri.subject)) →
  rs.status = 200 ∧ (rq.method = .GET → rs.graph.isSome)

/-- WAC 3.2 #server-root-container-acl-authorization-control: "The ACL resource of the root
container MUST include an Authorization allowing the acl:Control access privilege", for every
storage root of the state. -/
def wac_server_root_container_acl_authorization_control (st : St) : Prop :=
  ∀ r ∈ st.storages, RootAclHasControl st.aclStore r

/-- WAC 5.3.1 #server-read-operation: a successful read (GET, HEAD) of a resource matched an
Authorization allowing acl:Read on the resource. -/
def wac_server_read_operation (env : Env) (st : St) (rq : Req) (rs : Resp) : Prop :=
  (rq.method = .GET ∨ rq.method = .HEAD) → rq.uri.aux = none → Is2xx rs →
  Granted env st rq ⟨rq.uri, [.read]⟩

/-- WAC 5.3.1 #server-create-operation, for PUT and PATCH: a successful request to a missing
resource matched acl:Append or acl:Write on every resource it creates (the target and, per the
Note "Container Permissions", each missing intermediate container). -/
def wac_server_create_operation (env : Env) (st : St) (rq : Req) (rs : Resp) : Prop :=
  (rq.method = .PUT ∨ rq.method = .PATCH) → rq.uri.aux = none → (st.get? rq.uri).isNone = true →
  Is2xx rs → ∀ c ∈ newResources st rq.uri, Granted env st rq ⟨c, [.append, .write]⟩

/-- WAC 5.3.1 #server-create-operation, for POST: `created` is the member the server creates
(a server-specific function of the request). -/
def wac_server_create_operation_post (env : Env) (st : St) (rq : Req) (rs : Resp) (created : Option Uri) : Prop :=
  rq.method = .POST → Is2xx rs → ∀ c, created = some c → Granted env st rq ⟨c, [.append, .write]⟩

/-- WAC 5.3.1 #server-update-operation: a successful update (PUT, PATCH) of an existing
resource matched acl:Append or acl:Write on it. -/
def wac_server_update_operation (env : Env) (st : St) (rq : Req) (rs : Resp) : Prop :=
  (rq.method = .PUT ∨ rq.method = .PATCH) → rq.uri.aux = none → (st.get? rq.uri).isSome = true →
  Is2xx rs → Granted env st rq ⟨rq.uri, [.append, .write]⟩

/-- WAC 5.3.1 #server-delete-operation: a successful DELETE matched acl:Write on the resource
and on the containing container. -/
def wac_server_delete_operation (env : Env) (st : St) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .DELETE → rq.uri.aux = none → Is2xx rs →
  Granted env st rq ⟨rq.uri, [.write]⟩ ∧ ∀ c, rq.uri.parent = some c → Granted env st rq ⟨c, [.write]⟩

/-- WAC 5.3.1 #server-control-operation: a successful read or write of an ACL resource matched
acl:Control on the resource. -/
def wac_server_control_operation (env : Env) (st : St) (rq : Req) (rs : Resp) : Prop :=
  rq.uri.aux = some .acl → rq.method ≠ .OPTIONS → Is2xx rs →
  Granted env st rq ⟨rq.uri.subject, [.control]⟩

/-- WAC 5.3.2 #server-cors-acao-acah: "When a server participates in the CORS protocol [FETCH]
and authorization is granted to an HTTP request including the Origin header, the server MUST
include the HTTP Access-Control-Allow-Origin and Access-Control-Allow-Headers headers". -/
def wac_server_cors_acao_acah (rq : Req) (rs : Resp) : Prop :=
  rq.origin.isSome = true → Is2xx rs → rs.acao.isSome = true ∧ rs.acah ≠ []

/-- WAC 5.3.4 #server-wac-allow: "Servers MUST advertise client's access privileges on a
resource by including the WAC-Allow HTTP header ... in the response of HTTP GET and HEAD
requests." -/
def wac_server_wac_allow (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → (rq.method = .GET ∨ rq.method = .HEAD) → rs.wacAllow.isSome = true

/-- WAC 5.3.4 #server-cors-aceh-wac-allow: "the server MUST include WAC-Allow in the
Access-Control-Expose-Headers field-value". -/
def wac_server_cors_aceh_wac_allow (rq : Req) (rs : Resp) : Prop :=
  rq.origin.isSome = true → "WAC-Allow" ∈ rs.aceh

/-- WAC 5.3.4 #client-wac-allow and 6.1 #client-wac-allow-parsing (clients): the access
privileges a client reads from a response (`clientWacAllow`, in `WacAllow`). -/
def clientPrivileges (rs : Resp) : Option (List Mode × List Mode) := rs.wacAllow.bind clientWacAllow

/-! ## Solid Protocol -/

/-- 2.1 #server-tls-https-redirect: "When both http and https URI schemes are supported, the
server MUST redirect all http URIs to their https counterparts using a response with a 301
status code and a Location header field." -/
def sp_server_tls_https_redirect (rq : Req) (rs : Resp) : Prop :=
  rq.insecure = true → rs.status = 301 ∧ rs.location.isSome = true

/-- 2.1 #server-unauthenticated: "When a client does not provide valid credentials when
requesting a resource that requires it ..., servers MUST send a response with a 401 status
code (unless 404 is preferred for security reasons)": a refusal of an unauthenticated request
is never 403. -/
def sp_server_unauthenticated (rq : Req) (rs : Resp) : Prop :=
  rq.agent = none → rs.status ≠ 403

/-- 2.1 #server-content-type-includes: "Server MUST generate a Content-Type header field in a
message that contains content." -/
def sp_server_content_type_includes (rs : Resp) : Prop :=
  (rs.graph.isSome = true ∨ rs.bytes.isSome = true) → rs.contentType.isSome = true

/-- 2.1 #server-content-type-missing: "Server MUST reject PUT, POST, and PATCH requests that
contain content but lack the Content-Type header field, with a status code of 400." -/
def sp_server_content_type_missing (rq : Req) (rs : Resp) : Prop :=
  rq.insecure = false → (rq.method = .PUT ∨ rq.method = .POST ∨ rq.method = .PATCH) →
  rq.body.isSome = true → rq.contentType = none → rs.status = 400

/-- 2.2 #client-content-type-includes (clients): "Clients MUST use the Content-Type HTTP header
field in PUT, POST, and PATCH requests that contain content". -/
def sp_client_content_type_includes (rq : Req) : Prop :=
  (rq.method = .PUT ∨ rq.method = .POST ∨ rq.method = .PATCH) → rq.body.isSome = true →
  rq.contentType.isSome = true

/-- 3.1 #server-uri-trailing-slash-distinct: "If two URIs differ only in the trailing slash, and
the server has associated a resource with one of them, then the other URI MUST NOT correspond
to another resource." -/
def sp_server_uri_trailing_slash_distinct (st : St) : Prop :=
  ∀ u, (st.get? u).isSome = true → u.segs ≠ [] → (st.get? u.twin).isSome = false

/-- 3.1 #server-authorization-redirect: "Servers MUST authorize prior to this optional
redirect": a 301 to the slash twin follows a granted read of the twin. -/
def sp_server_authorization_redirect (env : Env) (st : St) (rq : Req) (rs : Resp) : Prop :=
  rq.insecure = false → rs.status = 301 → rs.location = some rq.uri.twin.str →
  Authorized env st rq (opNeeds (.read rq.uri.twin))

/-- 4.1 #server-storage: "Servers MUST provide one or more storages." -/
def sp_server_storage (st : St) : Prop := st.storages ≠ []

/-- 4.1 #server-storage-nonoverlapping: "When a server supports multiple storages, the URIs MUST
be allocated to non-overlapping space" (each storage is a root container; distinct origins). -/
def sp_server_storage_nonoverlapping (st : St) : Prop :=
  (∀ r ∈ st.storages, r.segs = [] ∧ r.aux = none) ∧ (st.storages.map (·.origin)).Nodup

/-- 4.1 #server-link-storage: "Servers MUST advertise the storage resource by including the HTTP
Link header field with rel="type" targeting http://www.w3.org/ns/pim/space#Storage when
responding to storage's request URI." -/
def sp_server_link_storage (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.uri ∈ st.storages → ("type", V.pimStorage) ∈ rs.links

/-- 4.1 #server-storage-description: "Servers MUST include the Link header field with
rel="http://www.w3.org/ns/solid/terms#storageDescription" targeting the URI of the storage
description resource in the response of HTTP GET, HEAD and OPTIONS requests targeting a
resource in a storage." -/
def sp_server_storage_description (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → (rq.method = .GET ∨ rq.method = .HEAD ∨ rq.method = .OPTIONS) →
  ∃ d, (V.solidStorageDescription, d) ∈ rs.links

/-- 4.1 #server-storage-track-owner: "Servers MUST keep track of at least one owner of a storage
in an implementation defined way." -/
def sp_server_storage_track_owner (st : St) : Prop :=
  ∀ r ∈ st.storages, ∃ w, (r, w) ∈ st.owners

/-- 4.1 #server-storage-link-owner: "When a server wants to advertise the owner of a storage,
the server MUST include the Link header field with rel="http://www.w3.org/ns/solid/terms#owner"
targeting the URI of the owner in the response of HTTP HEAD or GET requests targeting the root
container." -/
def sp_server_storage_link_owner (advertise : Bool) (st : St) (rq : Req) (rs : Resp) : Prop :=
  advertise = true → InScope st rq → (rq.method = .GET ∨ rq.method = .HEAD) → rq.uri ∈ st.storages →
  ∀ w, (rq.uri, w) ∈ st.owners → (V.solidOwner, w) ∈ rs.links

/-- 4.2 #server-basic-container (simplified): container responses advertise
`ldp:BasicContainer` and their representation lists the contained resources. -/
def sp_server_basic_container (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.uri.isContainer = true → ("type", V.ldpBasicContainer) ∈ rs.links

/-- 4.2 "There is a 1-1 correspondence between containment triples and relative reference
within the path name hierarchy": the containment triples of `c` are exactly those of the
resources whose parent is `c`. -/
def sp_containment_correspondence (st : St) : Prop :=
  ∀ (c x : Uri), tri c.str V.ldpContains x.str ∈ st.containment c ↔
    ∃ y ∈ st.children c, y.str = x.str

/-- 4.3 #server-auxiliary-resources-management: "When a subject resource is deleted its
auxiliary resources are also deleted by the server". -/
def sp_server_auxiliary_resources_management (st : St) (rq : Req) (rs : Resp) (st' : St) : Prop :=
  rq.method = .DELETE → rq.uri.aux = none → Is2xx rs →
  st'.auxGet? rq.uri.acl = none ∧ st'.auxGet? rq.uri.descr = none

/-- 4.3 #server-link-auxiliary-type: "Servers MUST advertise auxiliary resources associated with
a subject resource by responding to HEAD and GET requests by including the HTTP Link header
field with the rel parameter" (`acl` and `describedby`). -/
def sp_server_link_auxiliary_type (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → (rq.method = .GET ∨ rq.method = .HEAD) → rq.uri.aux = none →
  ("acl", rq.uri.acl.str) ∈ rs.links ∧ ("describedby", rq.uri.descr.str) ∈ rs.links

/-- 4.3.2 #server-description-resource-authorization: "When an HTTP request targets a
description resource, the server MUST apply the authorization rule that is used for the
subject resource": the requirements are those of the method on the subject. -/
def sp_server_description_resource_authorization (needs : St → Req → List Need) : Prop :=
  ∀ st rq, rq.uri.aux = some .desc →
    needs st rq = methodNeeds rq.method rq.uri.subject (st.get? rq.uri.subject).isSome
      rq.uri.subject.parent ((pmodesOf rq).contains .write) none

/-- 5 #server-method-not-allowed: "Servers MUST respond with the 405 status code to requests
using HTTP methods that are not supported by the target resource" (for authorized requests). -/
def sp_server_method_not_allowed (env : Env) (needs : List Need) (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.method ∉ allowedMethods st rq.uri → Authorized env st rq needs → rs.status = 405

/-- 5.1 #server-post-uri-assignment: "When a successful POST request creates a resource, the
server MUST assign a URI to that resource." -/
def sp_server_post_uri_assignment (rq : Req) (rs : Resp) : Prop :=
  rq.method = .POST → rs.status = 201 → rs.location.isSome = true

/-- 5.2 #server-safe-methods: "Servers MUST support the HTTP GET, HEAD and OPTIONS methods". -/
def sp_server_safe_methods (st : St) : Prop :=
  ∀ u, .GET ∈ allowedMethods st u ∧ .HEAD ∈ allowedMethods st u ∧ .OPTIONS ∈ allowedMethods st u

/-- 5.2 #server-allow-methods: "Servers MUST indicate the HTTP methods supported by the target
resource by generating an Allow header field in successful responses." -/
def sp_server_allow_methods (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → Is2xx rs → rs.allow = allowedMethods st rq.uri

/-- 5.2 #server-accept-headers: "When responding to authorized requests, servers MUST indicate
supported media types in the HTTP Accept-Patch, Accept-Post and Accept-Put response header
fields that correspond to acceptable HTTP methods listed in Allow header field value in
response to HTTP GET, HEAD and OPTIONS requests." -/
def sp_server_accept_headers (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → (rq.method = .GET ∨ rq.method = .HEAD ∨ rq.method = .OPTIONS) →
  (Method.PATCH ∈ rs.allow → rs.acceptPatch ≠ []) ∧ (Method.POST ∈ rs.allow → rs.acceptPost ≠ []) ∧
  (Method.PUT ∈ rs.allow → rs.acceptPut ≠ [])

/-- 5.3 #server-put-patch-intermediate-containers: after a successful PUT or PATCH every
ancestor container of the target exists. -/
def sp_server_put_patch_intermediate_containers (rq : Req) (rs : Resp) (st' : St) : Prop :=
  (rq.method = .PUT ∨ rq.method = .PATCH) → rq.uri.aux = none → Is2xx rs →
  ∀ c ∈ rq.uri.ancestors, (st'.get? c).isSome = true

/-- 5.3 #server-post-container: "Servers MUST allow creation of new resources by a POST request
to a URI path ending with /." -/
def sp_server_post_container (st : St) : Prop :=
  ∀ u, u.isContainer = true → .POST ∈ allowedMethods st u

/-- 5.3 #server-post-container-create-resource: "Servers MUST create resources with URI paths
ending with /{id} in container /." -/
def sp_server_post_container_create_resource (mint : Req → Option Uri) : Prop :=
  ∀ rq c, mint rq = some c → ∃ id, c.segs = rq.uri.segs ++ [id] ∧ c.origin = rq.uri.origin

/-- 5.3 #server-post-target-not-found: "When a POST method request targets a resource without an
existing representation, the server MUST respond with the 404 status code" (authorized
requests to subject resources). -/
def sp_server_post_target_not_found (env : Env) (needs : List Need) (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.method = .POST → rq.uri.aux = none → (st.get? rq.uri).isNone = true →
  rq.contentType.isSome = true → Authorized env st rq needs → rs.status = 404

/-- 5.3 #server-put-patch-auxiliary-resource: "When a PUT or PATCH request targets an auxiliary
resource, the server MUST create or update it." -/
def sp_server_put_patch_auxiliary_resource (rq : Req) (rs : Resp) (st' : St) : Prop :=
  (rq.method = .PUT ∨ rq.method = .PATCH) → rq.uri.aux.isSome = true → Is2xx rs →
  (st'.auxGet? rq.uri).isSome = true

/-- 5.3 #server-protect-containment: "Servers MUST NOT allow HTTP PUT or PATCH on a container to
update its containment triples; if the server receives such a request, it MUST respond with a
409 status code" (PUT form: the body contains a containment triple of the container). -/
def sp_server_protect_containment (env : Env) (needs : List Need) (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.method = .PUT → rq.uri.isContainer = true → (st.get? rq.uri).isSome = true →
  rq.contentType.isSome = true →
  (∃ g, rq.body = some (.rdf g) ∧ ∃ t ∈ g, t.s = rq.uri.term ∧ t.p = .iri V.ldpContains) →
  Authorized env st rq needs → rs.status = 409

/-- 5.3 #server-protect-contained-resource-metadata: "Servers MUST NOT allow HTTP POST, PUT and
PATCH to update a container's resource metadata statements; ... 409" (PUT form). -/
def sp_server_protect_contained_resource_metadata (env : Env) (needs : List Need) (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.method = .PUT → rq.uri.isContainer = true → (st.get? rq.uri).isSome = true →
  rq.contentType.isSome = true →
  (∃ g, rq.body = some (.rdf g) ∧ ∃ t ∈ g, protectedShape rq.uri t = true) →
  Authorized env st rq needs → rs.status = 409

/-- 5.3.1 #server-patch-n3-advertise: "Servers MUST indicate support of N3 Patch by listing
text/n3 as a field value of the Accept-Patch header field". -/
def sp_server_patch_n3_advertise (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → Method.PATCH ∈ rs.allow → "text/n3" ∈ rs.acceptPatch

/-- 5.3.1 #server-patch-n3-invalid: "Servers MUST respond with a 422 status code [RFC4918] if a
patch document does not satisfy all of the above constraints." -/
def sp_server_patch_n3_invalid (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.method = .PATCH → rq.contentType.isSome = true →
  (∃ d, rq.body = some (.n3 d) ∧ parsePatch d = none) →
  (rq.uri.aux.isNone = true → (st.get? rq.uri).isNone = true → (st.get? rq.uri.twin).isNone = true) →
  rs.status = 422

/-- 5.3.1 #server-n3-patch-where / -insert / -delete: a successful N3 PATCH was granted each
mode the patch requires. -/
def sp_server_n3_patch_modes (env : Env) (st : St) (rq : Req) (rs : Resp) : Prop :=
  rq.method = .PATCH → rq.uri.aux = none → Is2xx rs →
  ∀ m ∈ pmodesOf rq, Granted env st rq ⟨rq.uri, [m]⟩

/-- 5.3.1 #server-patch-n3-semantics-no-mapping: "If no such mapping exists, or if multiple
mappings exist, the server MUST respond with a 409 status code." -/
def sp_server_patch_n3_semantics_no_mapping (applyP : Option Graph → Patch → PatchOutcome) : Prop :=
  ∀ D p, (distinctMappings (D.getD []) p.conds).length ≠ 1 → applyP D p = .err 409

/-- 5.4 #server-delete-protect-root-container: "When a DELETE request targets storage's root
container or its associated ACL resource, the server MUST respond with the 405 status code." -/
def sp_server_delete_protect_root_container (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.method = .DELETE → rq.uri.subject ∈ st.storages → rq.uri.subject.segs = [] →
  (rq.uri.aux = none ∨ rq.uri.aux = some .acl) → rs.status = 405

/-- 5.4 #server-disallow-delete: "Server MUST exclude the DELETE method in the field value of the
Allow header field, in response to requests to these resources". -/
def sp_server_disallow_delete (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.uri.subject ∈ st.storages → rq.uri.subject.segs = [] →
  (rq.uri.aux = none ∨ rq.uri.aux = some .acl) → Method.DELETE ∉ rs.allow

/-- 5.4 #server-delete-remove-containment: "When a contained resource is deleted, the server MUST
also remove the corresponding containment triple." -/
def sp_server_delete_remove_containment (st : St) (rq : Req) (rs : Resp) (st' : St) : Prop :=
  rq.method = .DELETE → rq.uri.aux = none → Is2xx rs → ∀ c, rq.uri ∉ st'.children c

/-- 5.4 #server-delete-remove-empty-container / #server-delete-protect-nonempty-container: an
authorized DELETE of a container with members is answered 409 with a body, and does not
remove the container. -/
def sp_server_delete_protect_nonempty_container (env : Env) (needs : List Need) (st : St) (rq : Req) (rs : Resp) (st' : St) : Prop :=
  InScope st rq → rq.method = .DELETE → rq.uri.aux = none → rq.uri.subject ∉ st.storages →
  (st.get? rq.uri).isSome = true → st.children rq.uri ≠ [] → Authorized env st rq needs →
  rs.status = 409 ∧ rs.bytes.isSome = true ∧ st' = st

/-- 5.5 #server-representation-turtle-jsonld: "the server MUST satisfy GET requests on this
resource when the field value of the Accept header field requests a representation in
text/turtle or application/ld+json". -/
def sp_server_representation_turtle_jsonld (accept : List String) : Prop :=
  ("text/turtle" ∈ accept ∨ "application/ld+json" ∈ accept) → (negotiate accept).isSome = true

/-- 8.1 #server-cors-acao-vary: "the server MUST set the Access-Control-Allow-Origin header field
value to the valid Origin header field value from the request and list Origin in the Vary
header field value." -/
def sp_server_cors_acao_vary (rq : Req) (rs : Resp) : Prop :=
  ∀ o, rq.origin = some o → rs.acao = some o ∧ "Origin" ∈ rs.vary

/-- 8.1 #server-cors-aceh, #server-cors-enumerate: "The server MUST make all used response
headers readable for the Solid app through Access-Control-Expose-Headers"; "servers SHOULD
explicitly enumerate all used response header fields ... rather than resorting to *". -/
def sp_server_cors_aceh (rq : Req) (rs : Resp) : Prop :=
  rq.origin.isSome = true → (∀ h ∈ usedHeaders, h ∈ rs.aceh) ∧ "*" ∉ rs.aceh

/-- 8.1 #server-cors-accept-acah: "Servers SHOULD also explicitly list Accept under
Access-Control-Allow-Headers". -/
def sp_server_cors_accept_acah (rq : Req) (rs : Resp) : Prop :=
  rq.origin.isSome = true → "Accept" ∈ rs.acah

/-- 12.1.1 Accept-Put: "The presence of the Accept-Put header field in response to any method is
an implicit indication that PUT is allowed on the resource identified by the target URI." -/
def sp_accept_put_implies_put (rs : Resp) : Prop := rs.acceptPut ≠ [] → Method.PUT ∈ rs.allow

/-! ## Further clauses -/

/-- WAC 3.1 #client-acl-uri: "Clients MUST NOT derive the URI of the ACL resource through string
operations on the URI of the resource."  A client is a function from the resource URI and the
response it received to the ACL URI it uses; it does not derive the URI from the resource URI
when its answer is the same for every resource URI (it can depend on the response only). -/
def wac_client_acl_uri (c : Uri → Resp → Option String) : Prop :=
  ∀ (u u' : Uri) (rs : Resp), c u rs = c u' rs

/-- A client that discovers the ACL resource with `clientDiscoverAcl` (the target of the `acl`
link of the response). -/
def linkClient : Uri → Resp → Option String := fun _ rs => clientDiscoverAcl rs

/-- 4.1 #server-storage-nonoverlapping, in terms of URI space: a URI is in the space of a storage
`r` when it has the origin of `r` and the path of `r` is a prefix of its path. -/
def InStorageSpace (r u : Uri) : Prop := u.origin = r.origin ∧ r.segs <+: u.segs

/-- 4.1 #server-storage-nonoverlapping: "When a server supports multiple storages, the URIs MUST
be allocated to non-overlapping space": no URI is in the space of two different storages. -/
def sp_server_storage_nonoverlapping_space (st : St) : Prop :=
  ∀ r ∈ st.storages, ∀ s ∈ st.storages, r ≠ s → ∀ u, ¬ (InStorageSpace r u ∧ InStorageSpace s u)

/-- 5.5 #server-representation-write-redirect: "When a PUT, POST, PATCH or DELETE method request
targets a representation URL that is different than the resource URL, the server MUST respond
with a 307 or 308 status code and Location header field specifying the preferred URI
reference."  The map `pref` sends a URL to the preferred URI of its resource when it is the
URL of a representation (the document leaves the association of representations with resources
to the server). -/
def sp_server_representation_write_redirect (pref : Uri → Option Uri) (st : St) (rq : Req)
    (rs : Resp) : Prop :=
  InScope st rq →
  (rq.method = .PUT ∨ rq.method = .POST ∨ rq.method = .PATCH ∨ rq.method = .DELETE) →
  ∀ u, pref rq.uri = some u → u ≠ rq.uri →
    (rs.status = 307 ∨ rs.status = 308) ∧ rs.location = some u.str

/-- 5.3.1 #server-patch-n3-accept: "Servers MUST accept a PATCH request with an N3 Patch body
when the target of the request is an RDF document": a PATCH request with a content type and an
N3 body that is an N3 Patch (`parsePatch` succeeds) is answered neither 405 (method not
supported) nor 415 (media type not supported).  The clause is stated for every target, which
includes RDF documents. -/
def sp_server_patch_n3_accept (st : St) (rq : Req) (rs : Resp) : Prop :=
  InScope st rq → rq.method = .PATCH → rq.contentType.isSome = true →
  (∃ d, rq.body = some (.n3 d) ∧ (parsePatch d).isSome = true) →
  rs.status ≠ 405 ∧ rs.status ≠ 415

/-- 4.2 #server-basic-container: "The representation and behaviour of containers in Solid
corresponds to LDP Basic Container and MUST be supported by server."  The behaviour of an LDP
Basic Container is the delegated argument `ldp`; the translated part is the type link. -/
def sp_server_basic_container_ldp (ldp : St → Req → Resp → Prop) (st : St) (rq : Req)
    (rs : Resp) : Prop :=
  sp_server_basic_container st rq rs ∧ (InScope st rq → rq.uri.isContainer = true → ldp st rq rs)

/-- 11 #client-wac: a client conforms to Web Access Control (the part of WAC addressed to
clients: discovery of the ACL resource from the link, never from the URI).  Conformance to ACP
is the other alternative of the document and is not translated. -/
def sp_client_wac (c : Uri → Resp → Option String) : Prop := wac_client_acl_uri c

end Owl2Verify.SemWeb.Full.SolidWac
