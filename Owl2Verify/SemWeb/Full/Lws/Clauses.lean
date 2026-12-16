import Owl2Verify.SemWeb.Full.Lws.Server
/-!
  Owl2Verify.SemWeb.Full.Lws.Clauses

  Linked Web Storage Protocol 1.0 (W3C Working Draft 03 December 2026): the MUST / MUST NOT
  clauses of Sections 5.1.2, 6, 7, 8 and 10.1 with formal content, each as a decidable check on
  ANY server transition: state before `s`, request `q`, response `p`, state after `s'`.  The
  clause names carry their section numbers.  `Policy` supplies only what the clause speaks
  about (the linkset URI of a resource, the access decision of Section 4, what the server
  advertises, the RFC 6902 parameter); none of the clauses runs the reference server.

  `ServerClauses` collects them; `Lws.Examples` checks that the reference server `serve`
  satisfies every clause on the document's scenarios.
-/

namespace Owl2Verify.SemWeb.Full.Lws

/-! ## Helpers -/

/-- Kernel-friendly equality of resources (all fields the clauses observe). -/
def Res.beq (a b : Res) : Bool :=
  strEq a.uri b.uri && a.kind == b.kind && a.parent == b.parent && a.items == b.items &&
    strEq a.content b.content && strEq a.format b.format && a.etag == b.etag &&
    a.metaEtag == b.metaEtag && a.userLinks.length == b.userLinks.length &&
    (a.userLinks.zip b.userLinks).all (fun p => p.1.beq p.2)

/-- The two states hold the same resources (same order). -/
def sameRes (s s' : Store) : Bool :=
  s.res.length == s'.res.length && (s.res.zip s'.res).all (fun p => p.1.beq p.2)

/-- Is the status a success (2xx)? -/
def Resp.ok (p : Resp) : Bool := 200 ≤ p.status && p.status < 300

/-- Is the status a client error (4xx)? -/
def Resp.clientError (p : Resp) : Bool := 400 ≤ p.status && p.status < 500

/-- Is the request a read (GET or HEAD)? -/
def Req.isRead (q : Req) : Bool := q.method == .GET || q.method == .HEAD

/-- The resource whose linkset the request targets, if any. -/
def linksetOfReq (pol : Policy) (s : Store) (q : Req) : Option Res :=
  if s.has q.target then none else linksetTarget pol s q.target

/-- The links a linkset PUT / PATCH asks for (RFC 6902 applied through `pol.jsonPatch`), when
the request targets a linkset resource. -/
def requestedLinks (pol : Policy) (s : Store) (q : Req) : Option (Res × List Link) :=
  match linksetOfReq pol s q with
  | none => none
  | some r =>
    let doc : Option Json := match q.method, q.body with
      | .PATCH, .json pa => pol.jsonPatch (linksetJson pol r) pa
      | .PUT, .json d => some d
      | _, _ => none
    match doc.bind parseLinkset with
    | some (_, ls) => some (r, ls)
    | none => none

/-- The resource a request on a linkset asks to move, with the requested destination (when
exactly one `up` link is requested and it differs from the current parent). -/
def requestedMove (pol : Policy) (s : Store) (q : Req) : Option (Res × String) :=
  match requestedLinks pol s q with
  | some (r, ls) => match linksOf ls "up", r.parent with
    | [u], some p => if strEq u.target p then none else some (r, u.target)
    | _, _ => none
  | none => none

/-! ## Section 8 (preamble): atomicity -/

/-- 8: "Implementations MUST handle these operations atomically and consistently, meaning each
operation either succeeds completely or fails without partial side effects": a request that
fails (4xx / 5xx) leaves the resources unchanged. -/
def c8_atomic (s : Store) (p : Resp) (s' : Store) : Bool :=
  p.status < 400 || sameRes s s'

/-- 8.3: "Servers MUST ensure atomicity between the resource state and its metadata during
reads": a read changes nothing. -/
def c8_3_readNoChange (s : Store) (q : Req) (s' : Store) : Bool := !q.isRead || sameRes s s'

/-! ## Section 5.1.2: discovery -/

/-- 5.1.2: "All responses to GET and HEAD requests targeting storage resources MUST include a
Link header whose target is the canonical URI of the storage, including a relation (rel)
parameter whose value equals https://www.w3.org/ns/lws#storage."  Read for successful
responses (Observation 4). -/
def c5_1_2_storageLink (s : Store) (q : Req) (p : Resp) : Bool :=
  !(q.isRead && p.ok && (s.has q.target || strEq q.target s.storage)) ||
    hasLink p.links storageRel s.storage

/-- 5.1.2: "Requests for the storage URI MUST return a document that conforms to the storage
description resource data model with a media type of application/cid, unless content
negotiation requires a different format" (GET requests that do not ask for the container
form). -/
def c5_1_2_description (U : UriSyntax) (cidValid : Json → Bool) (s : Store) (q : Req)
    (p : Resp) : Bool :=
  !(q.method == .GET && strEq q.target s.storage && !q.accept.any (fun m => m.beq lwsJsonLd)) ||
    (p.status == 200 && p.contentType.any (fun m => strEq m.type cidMediaType) &&
      match p.body with
      | .json d => conformingStorageDescription U cidValid s.storage s.root d
      | _ => false)

/-! ## Section 6: logical organisation -/

/-- 6.2 / 8.1.1: "Servers MUST include a Link header with rel="up" pointing to the parent
container in responses to GET and HEAD requests on any non-root resource" (successful
responses). -/
def c6_2_up (s : Store) (q : Req) (p : Resp) : Bool :=
  match s.find? q.target with
  | some r => match r.parent with
    | some par => !(q.isRead && p.ok) || hasLink p.links "up" par
    | none => true
  | none => true

/-- 6.3: "The server MUST maintain containment integrity at all times" (state conditions No
orphans, No cycles, and agreement of `up` and `items`). -/
def c6_3_integrity (s s' : Store) : Bool := !containmentIntegrity s || containmentIntegrity s'

/-- 6.3 "Creation: When a new resource is created in a container, the server MUST atomically
add the resource to the container's items list." -/
def c6_3_creation (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  !(q.method == .POST && p.status == 201) ||
    match p.location with
    | some u => !s.has u && s'.has u && strIn u (s'.itemsOf q.target) &&
        s'.parentOf u == some q.target
    | none => false

/-- 6.3 "Deletion: When a resource is deleted, the server MUST atomically remove it from its
parent container's items list"; 8.5 the same. -/
def c6_3_deletion (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  !(q.method == .DELETE && p.ok) ||
    (!s'.has q.target && match s.parentOf q.target with
      | some par => !strIn q.target (s'.itemsOf par)
      | none => true)

/-- 6.3 "Deleting a container requires the container to be empty, unless recursive deletion is
explicitly requested"; 8.5 "If the container is not empty and recursion is not requested, the
server MUST reject the request with 409 Conflict." (for an authorized request) -/
def c8_5_nonEmpty (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  !(q.method == .DELETE && pol.auth q.agent .delete q.target && q.depth != some "infinity" &&
      !(s.itemsOf q.target).isEmpty && (q.ifMatch.isNone ||
        q.ifMatch == (s.find? q.target).map (·.etag))) ||
    p.status == 409

/-- 6.3 "Move: When the up link of a resource is changed, the server MUST atomically remove the
resource from the items list of its former parent container and add it to the items list of
the destination container"; 8.6 "Effect on containment" (identifier preserved), with the
renamed resource found through the `moved` record otherwise. -/
def c6_3_move (pol : Policy) (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  match requestedMove pol s q with
  | none => true
  | some (r, dest) =>
    !p.ok ||
      (let newU := match s'.moved.find? (fun m => strEq m.1 r.uri) with
         | some (_, n) => n
         | none => r.uri
       let oldP := r.parent.getD ""
       strIn newU (s'.itemsOf dest) && !strIn r.uri (s'.itemsOf oldP) &&
         !strIn newU (s'.itemsOf oldP) && s'.parentOf newU == some dest)

/-! ## Section 6.5 and 7.1: container representations -/

/-- The identifiers listed in a container representation. -/
def listedIds (j : Json) : List String := (j.getArr "items").filterMap (fun x => x.getStr? "id")

/-- 6.5 on a successful unpaginated GET of a container (paginated listings are checked page
by page by `c10_1_3_links`; the union of pages is not observed by one transition). -/
def c6_5_listing (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  !(q.method == .GET && p.status == 200 && s.isContainer q.target &&
      !p.links.any (fun l => strEq l.rel "first")) ||
    match p.body with
    | .json j => listingOkB s (fun u => pol.auth q.agent .read u) q.target (listedIds j)
    | _ => false

/-- 7.1.1 to 7.1.3: a successful GET of a container in the LWS JSON-LD media type returns a
container representation with the required properties, whose `id` is the container, and in
which each data resource description includes the media type of its last create / replace. -/
def c7_1_rep (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  !(q.method == .GET && p.status == 200 && s.isContainer q.target) ||
    match p.body with
    | .json j => validContainerRep pol.uri false j && j.getStr? "id" == some q.target &&
        (j.getArr "items").all (fun x => match x.getStr? "id" with
          | some u => match s.find? u with
            | some r => r.kind == .container || reprIncludesLast r x
            | none => false
          | none => false)
    | _ => false

/-! ## Section 8.1.1: metadata and linkset resources -/

/-- 8.1.1 "A resource's linkset is discoverable via a Link header with the relation
rel="linkset""; 8.3 "All responses MUST integrate with metadata ... including Link headers for
key relations such as rel="linkset", rel="up", and rel="type"" and "the server MUST include
... an ETag header ... and Link headers with rel="linkset", rel="up", and rel="type"" (for
successful reads of a resource; `up` is checked by `c6_2_up`). -/
def c8_3_headers (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match s.find? q.target with
  | some r => !(q.isRead && p.status == 200) ||
      (p.etag.isSome && hasLink p.links "linkset" (pol.linksetOf r.uri) &&
        hasLink p.links "type" r.kind.iri)
  | none => true

/-- 8.3: "Respond with 200 OK, body containing the data, and Content-Type matching the stored
media type" (GET of a data resource). -/
def c8_3_contentType (s : Store) (q : Req) (p : Resp) : Bool :=
  match s.find? q.target with
  | some r => !(q.method == .GET && p.status == 200 && r.kind == .dataResource) ||
      (p.contentType.any (fun m => strEq m.type r.format) &&
        match p.body with | .text t => strEq t r.content | _ => false)
  | none => true

/-- 8.3 "Servers MUST support range requests per [RFC7233] for partial retrieval": on a GET
with a `Range` header on a data resource that is answered as a read, the response is a 206
with the satisfied ranges and the complete length, a 416 with the complete length when no range
is satisfiable, and a 200 only if the header is ignored (an invalid range spec, [RFC7233] section
2.1).  The octets are the characters of the stored content. -/
def c8_3_range (s : Store) (q : Req) (p : Resp) : Bool :=
  match s.find? q.target, q.range with
  | some r, some specs =>
    !(q.method == .GET && r.kind == .dataResource &&
        (p.status == 200 || p.status == 206 || p.status == 416)) ||
      (match resolveRanges r.content.length specs with
       | none => p.status == 200
       | some [] => p.status == 416 && p.completeLength == some r.content.length
       | some rs => p.status == 206 && p.completeLength == some r.content.length &&
           p.ranges == rs.map (fun x => (x.1, x.2, sliceContent r.content x.1 x.2)))
  | _, _ => true

/-- 8.3 "Servers SHOULD support conditional requests as defined in [RFC9110], including ...
date-based validators (like If-Modified-Since headers). If the resource or container listing
has not changed, respond with 304 Not Modified": a permitted read with `If-Modified-Since`, no
`If-None-Match`, and a resource not modified since, is answered with 304 (with
`Policy.notModifiedSince` for the date comparison). -/
def c8_3_modifiedSince (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match s.find? q.target, q.ifModifiedSince with
  | some r, some d =>
    !(q.isRead && q.ifNoneMatch.isNone && pol.auth q.agent .read r.uri &&
        pol.notModifiedSince r.modified d) || p.status == 304
  | _, _ => true

/-- 8.3: "The LWS server MUST support HEAD ... returning the same headers as GET ... but without
a body": a clause over the responses to the same request as GET and as HEAD in the same
state. -/
def c8_3_head (g h : Resp) : Bool :=
  g.status == h.status && g.etag == h.etag && g.links.length == h.links.length &&
    (g.links.zip h.links).all (fun x => x.1.beq x.2) &&
    (match g.contentType, h.contentType with
     | some a, some b => a.beq b
     | none, none => true
     | _, _ => false) &&
    (match h.body with | .none => true | _ => false)

/-- 8.1.1 "Media Type: A linkset resource MUST be available as application/linkset+json";
"Servers MUST include an ETag header ... in responses to GET and HEAD requests"; "Servers MUST
advertise support for GET and PATCH operations on the linkset resource via the Allow header";
"Servers MUST advertise support for JSON Patch [RFC6902] via the Accept-Patch header"; PUT, if
supported, "MUST be included in the Allow" header. -/
def c8_1_1_linksetRead (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match linksetOfReq pol s q with
  | some _ => !(q.isRead && p.status == 200) ||
      (p.contentType.any (fun m => strEq m.type linksetMedia) && p.etag.isSome &&
        p.allow.contains .GET && p.allow.contains .PATCH &&
        strIn jsonPatchMedia p.acceptPatch && (!pol.linksetPut || p.allow.contains .PUT))
  | none => true

/-- 8.1.1 "Replacement (PUT): ... If the server does not support PUT, it MUST reject the request
with 405 Method Not Allowed." -/
def c8_1_1_put405 (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match linksetOfReq pol s q with
  | some _ => !(q.method == .PUT && !pol.linksetPut) || p.status == 405
  | none => true

/-- 8.1.1 "Partial Updates (PATCH): ... Servers MUST support PATCH using
application/json-patch+json"; 8.4 "LWS server MUST minimally support JSON Patch": a PATCH in that
media type is not refused as an unsupported media type or method. -/
def c8_1_1_patchSupported (q : Req) (p : Resp) : Bool :=
  !(q.method == .PATCH && q.contentType == some jsonPatchMedia) ||
    p.status != 415

/-- 8.1.1 "Servers MUST preserve the links a client is not permitted to modify when applying a
patch"; 8.6 "Servers MUST preserve the links in the linkset resource that the client is not
permitted to modify, including server-managed links such as linkset and type". -/
def c8_1_1_preserve (pol : Policy) (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  match linksetOfReq pol s q with
  | none => true
  | some r =>
    !p.ok ||
      (let newU := match s'.moved.find? (fun m => strEq m.1 r.uri) with
         | some (_, n) => n
         | none => r.uri
       match s'.find? newU with
       | some r' => r'.kind == r.kind &&
           let keep := fun (x : Res) => x.userLinks.filter (fun l => !pol.clientModifiable l.rel)
           (keep r).length == (keep r').length &&
             ((keep r).zip (keep r')).all (fun x => x.1.beq x.2)
       | none => false)

/-- 8.4 "Conditional Requests for Metadata ... When a server receives a conditional request for
which the precondition fails, it MUST reject the request with a 412 Precondition Failed status
code." -/
def c8_4_linkset412 (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match linksetOfReq pol s q with
  | some r => !((q.method == .PUT && pol.linksetPut || q.method == .PATCH &&
        q.contentType == some jsonPatchMedia) &&
        q.ifMatch.isSome && q.ifMatch != some r.metaEtag) || p.status == 412
  | none => true

/-- 8.1.1 "Lifecycle: ... deleting a resource MUST result in the automatic removal of its
associated linkset resource": after a successful DELETE the linkset URI no longer names a
linkset. -/
def c8_1_1_lifecycle (pol : Policy) (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  !(q.method == .DELETE && p.ok && s.has q.target) ||
    (linksetTarget pol s' (pol.linksetOf q.target)).isNone

/-! ## Section 8.2: create -/

/-- 8.2 "On success, the server MUST return the 201 status code with the new URI in the
Location header. The server MUST include Link headers for key server-managed metadata,
including a link to the parent container (rel="up"), and a link to the created resource's
dedicated linkset resource (rel="linkset"; type="application/linkset+json")." -/
def c8_2_created (pol : Policy) (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  !(q.method == .POST && p.ok && s.isContainer q.target) ||
    (p.status == 201 && match p.location with
      | some u => s'.has u && hasLink p.links "up" q.target &&
          p.links.any (fun l => strEq l.rel "linkset" && strEq l.target (pol.linksetOf u) &&
            l.attrs.any (fun a => strEq a.1 "type" && strEq a.2 linksetMedia))
      | none => false)

/-- 8.2 "Server-managed metadata MUST be generated automatically by the server upon creation and
MUST NOT be overridden by client-provided links"; "To create a Container, the client MUST
include a Link header with rel="type" pointing to the Container type": the new resource's `up`
link is the target container whatever `up` links the client sent, its kind is a container
exactly when the type link was sent, and its user links contain no server-managed relation. -/
def c8_2_serverManaged (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  !(q.method == .POST && p.status == 201 && s.isContainer q.target) ||
    match p.location.bind s'.find? with
    | some r => r.parent == some q.target &&
        (r.kind == .container) == hasLink q.links "type" (lws "Container") &&
        r.userLinks.all (fun l => !strIn l.rel systemRels && !strEq l.rel "up")
    | none => false

/-- 8.2 "Target Not Found: The specified target container does not exist" mapped by 8.7 to 404:
a POST to a URI that names nothing the server holds is answered 404. -/
def c8_2_notFound (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  !(q.method == .POST && !s.has q.target && !strEq q.target s.storage &&
      (linksetTarget pol s q.target).isNone && (pageTarget pol s q.target).isNone &&
      (s.moved.find? (fun m => strEq m.1 q.target)).isNone) ||
    p.status == 404

/-! ## Section 8.4: update -/

/-- 8.4 "LWS servers MUST handle PUT and PATCH requests on resource URIs as modifications to the
resource content only, with no default impact on the associated linkset resource" (without
`Prefer: set-linkset`, the user links are unchanged). -/
def c8_4_contentOnly (s : Store) (q : Req) (s' : Store) : Bool :=
  !((q.method == .PUT || q.method == .PATCH) && s.has q.target && !strIn "set-linkset" q.prefer) ||
    match s.find? q.target, s'.find? q.target with
    | some r, some r' => r.userLinks.length == r'.userLinks.length &&
        (r.userLinks.zip r'.userLinks).all (fun x => x.1.beq x.2)
    | _, _ => true

/-- 8.4 "Servers that do not support combined updates MUST ignore the preference or respond with
501 Not Implemented" and, when supported, "the server MUST interpret the provided Link headers as
a replacement (for PUT) or partial update (for PATCH) to the linkset": on success with the
preference, a server that supports it has the client links among the user links; one that does
not support it leaves the user links unchanged or answers 501. -/
def c8_4_setLinkset (pol : Policy) (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  !((q.method == .PUT || q.method == .PATCH) && s.has q.target && strIn "set-linkset" q.prefer) ||
    if pol.setLinkset then
      !p.ok || match s'.find? q.target with
        | some r' => (clientLinks pol q.links).all (fun l => r'.userLinks.any (fun m => m.beq l))
        | none => false
    else
      p.status == 501 || match s.find? q.target, s'.find? q.target with
        | some r, some r' => r.userLinks.length == r'.userLinks.length
        | _, _ => true

/-! ## Section 8.5: delete -/

/-- 8.5 "On success, the server MUST respond with 204 No Content." -/
def c8_5_204 (s : Store) (q : Req) (p : Resp) : Bool :=
  !(q.method == .DELETE && p.ok && s.has q.target) || p.status == 204

/-- 8.5 "If the client lacks authorization, the server MUST return 403 Forbidden (if the client's
identity is known but permissions are insufficient) or 401 Unauthorized (if no valid
authentication is provided). In cases where revealing resource existence poses a security risk,
the server MAY return 404 Not Found instead." -/
def c8_5_auth (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  !(q.method == .DELETE && s.has q.target && !pol.auth q.agent .delete q.target) ||
    (match q.agent with
     | none => p.status == 401 || p.status == 404
     | some _ => p.status == 403 || p.status == 404)

/-- 8.7 "Unknown Requester | 401 Unauthorized | ... The WWW-Authenticate header indicates how the
client can authenticate" (and 8 "WWW-Authenticate headers on 401 responses"). -/
def c8_7_401 (p : Resp) : Bool := p.status != 401 || p.wwwAuthenticate

/-! ## Section 8.6: moving resources -/

/-- 8.6 "A server that does not allow it MUST reject the request with an appropriate 4xx status
code" (and for containers: "A server that supports moving data resources but not containers
MUST reject such a request"). -/
def c8_6_unsupported (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match requestedMove pol s q with
  | some (r, _) =>
    !((r.kind == .dataResource && !pol.move.dataResources) ||
      (r.kind == .container && !pol.move.containers)) || p.clientError
  | none => true

/-- 8.6 "The destination MUST be an existing container. Servers MUST reject a patch that would
set the target of the up link to anything other than an existing container with an appropriate
4xx status code". -/
def c8_6_destination (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match requestedMove pol s q with
  | some (_, dest) => s.isContainer dest || p.clientError
  | none => true

/-- 8.6 "Servers MUST likewise reject a patch that would leave the resource without an up link"
(and the storage root never acquires one, 3). -/
def c8_6_noUp (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match requestedLinks pol s q with
  | some (r, ls) =>
    (match r.parent, linksOf ls "up" with
     | some _, [] => p.clientError || p.status == 401 || p.status == 403
     | none, _ :: _ => p.clientError
     | _, _ => true)
  | none => true

/-- 8.6 "a container MUST NOT be moved into itself or into one of its own descendants". -/
def c8_6_cycle (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match requestedMove pol s q with
  | some (r, dest) => !(strEq dest r.uri || s.isDescendant dest r.uri) || p.clientError
  | none => true

/-- 8.6 "A server MUST NOT apply a change to an up link unless the requesting agent is authorized
both to perform the delete resource operation on the resource being moved and to perform the
create resource operation in the destination container"; for containers "the authorization
required to delete it recursively ... A server MUST evaluate that authorization for the whole
subtree before applying the change, and MUST NOT apply the change partially." -/
def c8_6_auth (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  match requestedMove pol s q with
  | some (r, dest) => !p.ok ||
      (pol.auth q.agent .delete r.uri && (s.descendants r.uri).all (fun d => pol.auth q.agent .delete d) &&
        pol.auth q.agent .create dest)
  | none => true

/-- 8.6 "the ETag of both containers MUST be updated to reflect the change". -/
def c8_6_etags (pol : Policy) (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  match requestedMove pol s q with
  | some (r, dest) => !p.ok ||
      (let e := fun (t : Store) (u : String) => (t.find? u).map (·.etag)
       e s dest != e s' dest && e s (r.parent.getD "") != e s' (r.parent.getD ""))
  | none => true

/-- 8.6 "The content of the moved resource and its user-defined metadata are unaffected by the
move. ... Auxiliary resources whose lifetime is bound to the moved resource remain bound to it
after the move." (content and format; the linkset follows the resource by construction) -/
def c8_6_content (pol : Policy) (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  match requestedMove pol s q with
  | some (r, _) => !p.ok ||
      (let newU := match s'.moved.find? (fun m => strEq m.1 r.uri) with
         | some (_, n) => n
         | none => r.uri
       match s'.find? newU with
       | some r' => strEq r.content r'.content && strEq r.format r'.format
       | none => false)
  | none => true

/-- 8.6 "A server that does not preserve the identifier of a moved resource MUST respond with
200 OK and a representation of the updated linkset resource whose anchor is the new identifier
of the resource, and MUST include a Content-Location header field carrying the new identifier
of the linkset resource itself." -/
def c8_6_newIdentifier (pol : Policy) (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  match requestedMove pol s q with
  | some (r, _) =>
    match s'.moved.find? (fun m => strEq m.1 r.uri) with
    | some (_, n) => !p.ok || strEq n r.uri ||
        (p.status == 200 && p.contentLocation == some (pol.linksetOf n) &&
          match p.body with
          | .json j => (parseLinkset j).any (fun x => strEq x.1 n)
          | _ => false)
    | none => true
  | none => true

/-- 8.6 (SHOULD) "A server that advertises support for moving resources and emits notifications
SHOULD describe a successful move with a single Move activity". -/
def c8_6_moveActivity (pol : Policy) (s : Store) (q : Req) (p : Resp) (s' : Store) : Bool :=
  match requestedMove pol s q with
  | some _ => !p.ok ||
      (match s'.events.drop s.events.length with
       | [e] => strEq e.kind "Move"
       | _ => false)
  | none => true

/-! ## Section 10.1.2 and 10.1.3 -/

/-- 10.1.2 "Servers MUST honor requests for application/ld+json;
profile="https://www.w3.org/ns/lws/v1" on containers, and MUST set the Content-Type response
header to the media type of the selected representation, including any profile parameter";
"If the server selects such a media type, the response MUST conform to the LWS profile, and its
Content-Type MUST include the same profile parameter". -/
def c10_1_2_negotiation (pol : Policy) (s : Store) (q : Req) (p : Resp) : Bool :=
  !(q.method == .GET && s.isContainer q.target && p.status == 200 &&
      q.accept.any (fun m => m.beq lwsJsonLd)) ||
    (p.contentType.any (fun m => m.beq lwsJsonLd) &&
      match p.body with | .json j => validContainerRep pol.uri false j | _ => false)

/-- 10.1.3.2: "rel="first" ... MUST be present on paginated responses"; "rel="next" ... MUST be
present when there are subsequent pages. MUST be omitted on the last page"; "rel="prev" ... MUST
be omitted on the first page"; 10.1.3.3 "When a paginated response is returned, the server MUST
respond with 200 OK".  A response is paginated when it carries any of the four pagination
relations; it is the first page when its `first` link targets the request URI or the request
targets the container itself (10.1.3.3 "A client requests the composite resource's URI to
obtain the first page"), and the last page when its `last` link targets the request URI. -/
def c10_1_3_links (s : Store) (q : Req) (p : Resp) : Bool :=
  let has := fun (rel : String) => p.links.any (fun l => strEq l.rel rel)
  let targets := fun (rel : String) => p.links.any (fun l => strEq l.rel rel && strEq l.target q.target)
  !(q.isRead && (has "first" || has "next" || has "prev" || has "last")) ||
    (p.status == 200 && has "first" &&
      (!(targets "first" || s.has q.target) || !has "prev") &&
      (!targets "last" || !has "next"))

/-- 10.1.3.2 as data: the pagination links of page `i` of `np` pages satisfy the rules: `first`
present; `next` present iff not the last page; `prev` absent on the first page. -/
def paginationOk (links : List Link) (i np : Nat) : Bool :=
  let has := fun (rel : String) => links.any (fun l => strEq l.rel rel)
  has "first" && (has "next" == decide (i + 1 < np)) && (i != 0 || !has "prev")

/-! ## All clauses -/

/-- The clauses on one transition. -/
def serverClauses (pol : Policy) (cidValid : Json → Bool) (s : Store) (q : Req) (p : Resp)
    (s' : Store) : Bool :=
  c8_atomic s p s' && c8_3_readNoChange s q s' && c5_1_2_storageLink s q p &&
  c5_1_2_description pol.uri cidValid s q p && c6_2_up s q p && c6_3_integrity s s' &&
  c6_3_creation s q p s' && c6_3_deletion s q p s' && c8_5_nonEmpty pol s q p &&
  c6_3_move pol s q p s' && c6_5_listing pol s q p && c7_1_rep pol s q p &&
  c8_3_headers pol s q p && c8_3_contentType s q p && c8_3_range s q p &&
  c8_3_modifiedSince pol s q p && c8_1_1_linksetRead pol s q p &&
  c8_1_1_put405 pol s q p && c8_1_1_patchSupported q p && c8_1_1_preserve pol s q p s' &&
  c8_4_linkset412 pol s q p && c8_1_1_lifecycle pol s q p s' && c8_2_created pol s q p s' &&
  c8_2_serverManaged s q p s' && c8_2_notFound pol s q p && c8_4_contentOnly s q s' &&
  c8_4_setLinkset pol s q p s' && c8_5_204 s q p && c8_5_auth pol s q p && c8_7_401 p &&
  c8_6_unsupported pol s q p && c8_6_destination pol s q p && c8_6_noUp pol s q p &&
  c8_6_cycle pol s q p && c8_6_auth pol s q p && c8_6_etags pol s q p s' &&
  c8_6_content pol s q p s' && c8_6_newIdentifier pol s q p s' &&
  c10_1_2_negotiation pol s q p && c10_1_3_links s q p

/-- `ServerClauses`: a server transition satisfies every clause. -/
def ServerClauses (pol : Policy) (cidValid : Json → Bool) (s : Store) (q : Req) (p : Resp)
    (s' : Store) : Prop := serverClauses pol cidValid s q p s' = true

/-- The reference server satisfies the clauses on request `q` in state `s`. -/
def serveOk (pol : Policy) (cidValid : Json → Bool) (s : Store) (q : Req) : Bool :=
  let (p, s') := serve pol s q
  serverClauses pol cidValid s q p s'

/-! ## Section 8.7: summary of HTTP status mappings (table rows) -/

/-- 8.7 table, column "HTTP status code", one row per LWS response (Conflict from 8.5 / 8.6
"409 Conflict"; Unknown Error is not in the table: 500 is the reference server's choice). -/
def statusOf : LwsResponse → Nat
  | .success => 200
  | .created => 201
  | .deleted => 204
  | .badRequest => 400
  | .unknownRequester => 401
  | .notPermitted => 403
  | .targetNotFound => 404
  | .conflict => 409
  | .unknownError => 500

/-- The LWS response a status denotes (8.7 read backwards; 404 may also stand for Not Permitted,
8.7 "MAY respond with 404 Not Found instead of 403 Forbidden"). -/
def responseOfStatus : Nat → Option LwsResponse
  | 200 => some .success
  | 201 => some .created
  | 204 => some .deleted
  | 400 => some .badRequest
  | 401 => some .unknownRequester
  | 403 => some .notPermitted
  | 404 => some .targetNotFound
  | 409 => some .conflict
  | 500 => some .unknownError
  | _ => none

theorem statusOf_roundtrip (r : LwsResponse) : responseOfStatus (statusOf r) = some r := by
  cases r <;> rfl

/-- 8.7: the table row's payload expectations that have formal content: Created carries a
`Location`; Unknown Requester carries `WWW-Authenticate`. -/
def c8_7_payload (p : Resp) : Bool :=
  (p.status != 201 || p.location.isSome) && (p.status != 401 || p.wwwAuthenticate)

end Owl2Verify.SemWeb.Full.Lws
