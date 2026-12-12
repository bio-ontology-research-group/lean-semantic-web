import Owl2Verify.SemWeb.Full.SolidWac.WacAllow
import Owl2Verify.SemWeb.Full.SolidWac.N3Patch
/-!
  Owl2Verify.SemWeb.Full.SolidWac.Server

  Solid Protocol (Draft Community Group Report, 12 May 2024, Version 0.11.0), Sections 2 to 8
  and 11, as one executable reference server whose authorization is Web Access Control:
  requests and responses are records (HTTP is a parameter model), the state is a set of
  resources keyed by URI with the containment hierarchy given by slash semantics, plus the
  auxiliary resources (ACL resources, description resources) that have a representation.

  Modelling notes.
  * Message framing, TLS, content parsing (Turtle, JSON-LD, N3) and serialisation are outside
    the model: a request body is already an RDF graph, an N3 patch document, or opaque bytes.
  * Each storage is the root container of one origin (so storages never overlap, 4.1).
  * Containment triples and contained-resource metadata are derived from the state at every
    GET (never stored), which makes the 1-1 correspondence of 4.2 hold by construction.
  * Content negotiation is reduced to a list of acceptable media types.
  * Authentication is outside: `Req.agent` is the verified agent, if any.
-/

namespace Owl2Verify.SemWeb.Full.SolidWac

/-! ## Messages -/

/-- A request body, already parsed. -/
inductive Body where
  | rdf (g : Graph)
  | n3 (d : N3Doc)
  | bytes (s : String)
  deriving DecidableEq, Repr

/-- An HTTP request: the parts the clauses observe. -/
structure Req where
  method : Method
  uri : Uri
  /-- the authenticated agent (WebID); none: no valid credentials -/
  agent : Option String
  /-- the Origin header field value -/
  origin : Option String
  /-- media types of the Accept header ([] = no Accept header) -/
  accept : List String
  contentType : Option String
  body : Option Body
  /-- the request used the `http` scheme -/
  insecure : Bool
  /-- POST: `Link: <ldp:BasicContainer>; rel="type"` asks for a container -/
  createContainer : Bool
  slug : Option String
  /-- Access-Control-Request-Headers of a preflight -/
  acrh : List String
  deriving DecidableEq, Repr

/-- An HTTP response: the parts the clauses observe. -/
structure Resp where
  status : Nat
  /-- Link header values as (rel, target) -/
  links : List (String × String)
  allow : List Method
  acceptPatch : List String
  acceptPost : List String
  acceptPut : List String
  wacAllow : Option String
  contentType : Option String
  graph : Option Graph
  bytes : Option String
  location : Option String
  acao : Option String
  acah : List String
  aceh : List String
  vary : List String
  deriving DecidableEq, Repr

/-- The empty response with a status. -/
def Resp.mk0 (s : Nat) : Resp := ⟨s, [], [], [], [], [], none, none, none, none, none, none, [], [], []⟩

/-! ## State -/

/-- A subject resource: an RDF source (graph) or a non-RDF source (bytes), its media type and
modification time. -/
structure Res where
  graph : Option Graph
  bytes : String
  media : String
  mtime : Nat
  deriving DecidableEq, Repr

/-- The server state. -/
structure St where
  /-- subject resources (containers and documents) -/
  res : List (Uri × Res)
  /-- auxiliary resources that have a representation -/
  aux : List (Uri × Graph)
  /-- storages (4.1), each the root container of its origin -/
  storages : List Uri
  /-- owners of storages (4.1 "Servers MUST keep track of at least one owner") -/
  owners : List (Uri × String)
  clock : Nat
  deriving Repr

/-- Server policy: the choices the documents leave open. -/
structure Policy where
  env : Env
  /-- answer 404 instead of 401 / 403 (2.1 "unless 404 is preferred for security reasons") -/
  preferNotFound : Bool
  /-- advertise the owner of a storage (4.1) -/
  advertiseOwner : Bool
  /-- the storage description resource of a storage (4.1) -/
  storageDescription : Uri → String
  /-- the name proposed for a resource created by POST, from the Slug header -/
  mint : Option String → String

/-- Look up a subject resource. -/
def St.get? (st : St) (u : Uri) : Option Res := (st.res.find? (fun p => p.1 == u)).map (·.2)

/-- Look up an auxiliary resource's representation. -/
def St.auxGet? (st : St) (u : Uri) : Option Graph := (st.aux.find? (fun p => p.1 == u)).map (·.2)

/-- The target has a representation. -/
def St.has (st : St) (u : Uri) : Bool :=
  if u.aux.isSome then (st.auxGet? u).isSome else (st.get? u).isSome

/-- Insert or replace a subject resource. -/
def St.put (st : St) (u : Uri) (r : Res) : St :=
  { st with res := (st.res.filter (fun p => p.1 != u)) ++ [(u, r)] }

/-- Insert or replace an auxiliary representation. -/
def St.putAux (st : St) (u : Uri) (g : Graph) : St :=
  { st with aux := (st.aux.filter (fun p => p.1 != u)) ++ [(u, g)] }

/-- Remove a subject resource and its auxiliary resources (4.3, 5.4). -/
def St.del (st : St) (u : Uri) : St :=
  { st with res := st.res.filter (fun p => p.1 != u),
            aux := st.aux.filter (fun p => p.1 != u.acl && p.1 != u.descr) }

/-- Remove an auxiliary representation. -/
def St.delAux (st : St) (u : Uri) : St := { st with aux := st.aux.filter (fun p => p.1 != u) }

/-- The storage that contains `u` (the root of its origin, if it is a storage). -/
def St.storageOf (st : St) (u : Uri) : Option Uri :=
  st.storages.find? (fun r => r.origin == u.origin)

/-- The store WAC evaluates: ACL association `u ↦ u.acl` for subject resources, the
representations of ACL resources, the slash hierarchy. -/
def St.aclStore (st : St) : AclStore :=
  ⟨fun u => if u.aux.isNone then some u.acl else none, fun a => st.auxGet? a, Uri.parent⟩

/-! ## 4.2 Containment and contained-resource metadata -/

/-- The resources contained in container `c`. -/
def St.children (st : St) (c : Uri) : List Uri :=
  (st.res.filter (fun p => p.1.parent == some c)).map (·.1)

/-- 4.2: containment triples of container `c` ("1-1 correspondence between containment triples
and relative reference within the path name hierarchy"). -/
def St.containment (st : St) (c : Uri) : Graph :=
  (st.children c).map (fun x => tri c.str V.ldpContains x.str)

/-- 4.2.1: contained resource metadata: `rdf:type` (media-type class), `stat:size`, `stat:mtime`,
`dcterms:modified` (size counted in triples or characters, time as a counter: simplified). -/
def St.metadata (st : St) (c : Uri) : Graph :=
  (st.res.filter (fun p => p.1.parent == some c)).flatMap (fun p =>
    let r := p.2
    let size := match r.graph with | some g => g.length | none => r.bytes.length
    [tri p.1.str V.rdfType ("http://www.w3.org/ns/iana/media-types/" ++ r.media ++ "#Resource"),
     ⟨p.1.term, .iri V.statSize, .lit (toString size)⟩,
     ⟨p.1.term, .iri V.statMtime, .lit (toString r.mtime)⟩,
     ⟨p.1.term, .iri V.dctermsModified, .lit (toString r.mtime)⟩])

/-- Server-protected triples of a container: containment and contained resource metadata. -/
def St.protectedOf (st : St) (c : Uri) : Graph := st.containment c ++ st.metadata c

/-- A triple has the shape of a protected statement of container `c`: `c ldp:contains ?x`, or
a metadata predicate about a resource contained in `c` by the slash hierarchy. -/
def protectedShape (c : Uri) (t : Triple) : Bool :=
  (decide (t.s = c.term) && decide (t.p = .iri V.ldpContains)) ||
  ([V.statSize, V.statMtime, V.dctermsModified].any (fun p => decide (t.p = .iri p)) &&
    (match t.s with
     | .iri x => decide (x.startsWith c.str) && decide (x ≠ c.str)
     | _ => false))

/-- The representation of a subject resource: its graph; for a container, plus containment and
metadata. -/
def St.repr (st : St) (u : Uri) (r : Res) : Option Graph :=
  r.graph.map (fun g => if u.isContainer then g ++ st.protectedOf u else g)

/-! ## Headers -/

/-- RDF media types served (5.5). -/
def rdfMediaTypes : List String := ["text/turtle", "application/ld+json"]

/-- The methods the target supports (5.2 Allow; 5.4: no DELETE on a root container or its ACL
resource). -/
def allowedMethods (st : St) (u : Uri) : List Method :=
  let isRoot := st.storages.contains u.subject && u.subject.segs.isEmpty
  let noDelete := isRoot && (u.aux.isNone || u.aux == some .acl)
  [.GET, .HEAD, .OPTIONS] ++ (if u.isContainer then [.POST] else []) ++ [.PUT, .PATCH] ++
    (if noDelete then [] else [.DELETE])

/-- Link headers for target `u`: `acl` (WAC 3.1), `describedby` (Solid 4.3), `type` links,
`pim:Storage` for a storage (4.1), `solid:storageDescription` (4.1), `solid:owner` (4.1, if
advertised), `describes` from a description resource (4.3.2). -/
def linksFor (pol : Policy) (st : St) (u : Uri) : List (String × String) :=
  (match st.storageOf u with
   | some r => [(V.solidStorageDescription, pol.storageDescription r)]
   | none => []) ++
  match u.aux with
  | some .desc => [("describes", u.subject.str)]
  | some .acl => []
  | none =>
    let isStorage := st.storages.contains u
    [("acl", u.acl.str), ("describedby", u.descr.str), ("type", V.ldpResource)] ++
    (if u.isContainer then [("type", V.ldpContainer), ("type", V.ldpBasicContainer)] else []) ++
    (if isStorage then [("type", V.pimStorage)] else []) ++
    (if isStorage && pol.advertiseOwner then
       (st.owners.filter (fun p => p.1 == u)).map (fun p => (V.solidOwner, p.2)) else [])

/-- The response header names the server uses (for Access-Control-Expose-Headers, 8.1). -/
def usedHeaders : List String :=
  ["Link", "Allow", "Accept-Patch", "Accept-Post", "Accept-Put", "WAC-Allow", "Content-Type",
   "Location", "Vary", "ETag", "Last-Modified"]

/-- Add CORS headers (Solid 8.1, WAC 5.3.2, 5.3.4) when the request has an Origin header. -/
def withCors (rq : Req) (rs : Resp) : Resp :=
  match rq.origin with
  | none => rs
  | some o => { rs with acao := some o, vary := rs.vary ++ ["Origin"], aceh := usedHeaders,
                        acah := rq.acrh ++ ["Accept", "Authorization", "Content-Type"] }

/-! ## Authorization (WAC 5.3) of a request -/

/-- New resources created by writing to `u`: the missing ancestors (intermediate containers,
5.3) and `u` itself, from the top. -/
def newResources (st : St) (u : Uri) : List Uri :=
  ((u.ancestors.reverse ++ [u]).filter (fun x => (st.get? x).isNone))

/-- The access requirements of a request.  ACL resource: Control on the subject (WAC 5.3.1).
Description resource: the requirements of the same method on the subject (Solid 4.3.2).
Otherwise both the method table of the WAC Note and the normative operation requirements
of WAC 5.3.1 (each new resource is a "create", its container needs Append or Write; PUT on a
new resource also needs Write on it; DELETE needs Write on the resource and its container),
and for PATCH the modes of the patch (Solid 5.3.1). -/
def reqNeeds (st : St) (rq : Req) (child : Option Uri) (pmodes : List Mode) : List Need :=
  let u := rq.uri
  match u.aux with
  | some .acl => if rq.method = .OPTIONS then [] else opNeeds (.control u.subject)
  | some .desc =>
    methodNeeds rq.method u.subject (st.get? u.subject).isSome u.subject.parent
      (pmodes.contains .write) none
  | none =>
    match rq.method with
    | .GET | .HEAD => methodNeeds rq.method u true u.parent false none ++ opNeeds (.read u)
    | .OPTIONS => []
    | .POST => methodNeeds .POST u true u.parent false none ++
        (match child with | some c => opNeeds (.create c false) | none => [])
    | .PUT =>
      if (st.get? u).isSome then methodNeeds .PUT u true u.parent false none ++ opNeeds (.update u true)
      else (newResources st u).flatMap (fun x =>
        methodNeeds .PUT x false x.parent false none ++ opNeeds (.create x (x == u)))
    | .PATCH =>
      pmodes.map (fun m => (⟨u, [m]⟩ : Need)) ++
      (if (st.get? u).isSome then
        methodNeeds .PATCH u true u.parent (pmodes.contains .write) none ++
          opNeeds (.update u (pmodes.contains .write))
      else (newResources st u).flatMap (fun x =>
        methodNeeds .PATCH x false x.parent (pmodes.contains .write) none ++ opNeeds (.create x false)))
    | .DELETE => methodNeeds .DELETE u true u.parent false none ++ opNeeds (.delete u u.parent)

/-- The status for a refused request (Solid 2.1: 401 without valid credentials, unless 404 is
preferred; 403 otherwise). -/
def denyStatus (pol : Policy) (rq : Req) : Nat :=
  if pol.preferNotFound then 404 else if rq.agent.isNone then 401 else 403

/-! ## The reference server -/

/-- Choose the name of a resource created by POST in container `c`: the minted name, or the
first of `name-0`, `name-1`, ... that is free (neither it nor its slash twin exists). -/
def postChild (pol : Policy) (st : St) (c : Uri) (rq : Req) : Uri :=
  let base := pol.mint rq.slug
  let mk (n : String) : Uri := ⟨c.origin, c.segs ++ [n], rq.createContainer, none⟩
  let free (x : Uri) : Bool := (st.get? x).isNone && (st.get? x.twin).isNone
  let cands := base :: (List.range (st.res.length + 1)).map (fun k => base ++ "-" ++ toString k)
  match cands.find? (fun n => free (mk n)) with
  | some n => mk n
  | none => mk base

/-- The resource a write body creates. -/
def bodyRes (rq : Req) (clock : Nat) : Option Res :=
  match rq.body with
  | some (.rdf g) => some ⟨some g, "", rq.contentType.getD "text/turtle", clock⟩
  | some (.bytes s) => some ⟨none, s, rq.contentType.getD "application/octet-stream", clock⟩
  | some (.n3 _) => none
  | none => some ⟨if rq.uri.isContainer then some [] else none, "",
                  rq.contentType.getD "application/octet-stream", clock⟩

/-- Create the missing intermediate containers of `u` (5.3: "Servers MUST create intermediate
containers"). -/
def St.mkIntermediates (st : St) (u : Uri) : St :=
  (newResources st u).foldl (fun s x =>
    if x == u then s else s.put x ⟨some [], "", "text/turtle", st.clock⟩) st

/-- The root ACL resource keeps an Authorization allowing `acl:Control` (WAC 3.2). -/
def keepsControl (g : Graph) : Bool := (authorizations g).any (fun x => x.grantsMode .control)

/-- The content negotiation outcome for an RDF source: the media type served, if any. -/
def negotiate (accept : List String) : Option String :=
  if accept.isEmpty then some "text/turtle"
  else rdfMediaTypes.find? (fun m => accept.contains m || accept.contains "*/*")

/-- Pre-check of PATCH bodies: not N3 Patch (415) or violating its constraints (422, 5.3.1). -/
def prePatch (rq : Req) : Option Resp :=
  match rq.method, rq.body with
  | .PATCH, some (.n3 d) => if (parsePatch d).isNone then some (Resp.mk0 422) else none
  | .PATCH, _ => some (Resp.mk0 415)
  | _, _ => none

/-- Pre-checks for a target in a storage: 405 for DELETE where not allowed, the slash
redirect (after authorization), then the PATCH checks. -/
def preStorage (pol : Policy) (st : St) (rq : Req) : Option Resp :=
  let u := rq.uri
  if rq.method = .DELETE ∧ !(allowedMethods st u).contains .DELETE then some (Resp.mk0 405)
  else if u.aux.isNone && (st.get? u).isNone && (st.get? u.twin).isSome && rq.method ≠ .DELETE && rq.method ≠ .POST then
    if authorized pol.env st.aclStore ⟨rq.agent, rq.origin⟩ (opNeeds (.read u.twin)) then
      some { Resp.mk0 301 with location := some u.twin.str }
    else some (Resp.mk0 (denyStatus pol rq))
  else prePatch rq

/-- Answers given before authorization: http to https redirect (2.1), content without
Content-Type (2.1), no storage (404), DELETE of a root container or its ACL resource (5.4,
405), the trailing-slash redirect after authorization (3.1), PATCH bodies that are not N3
Patch (415) or violate its constraints (422, 5.3.1).  None of them changes the state. -/
def pre (pol : Policy) (st : St) (rq : Req) : Option Resp :=
  if rq.insecure then some { Resp.mk0 301 with location := some rq.uri.str }
  else if (rq.method = .PUT ∨ rq.method = .POST ∨ rq.method = .PATCH) ∧ rq.body.isSome ∧
      rq.contentType.isNone then some (Resp.mk0 400)
  else match st.storageOf rq.uri with
  | none => some (Resp.mk0 404)
  | some _ => preStorage pol st rq

/-- The N3 patch of a PATCH request. -/
def patchOf (rq : Req) : Option Patch :=
  match rq.method, rq.body with
  | .PATCH, some (.n3 d) => parsePatch d
  | _, _ => none

/-- The access modes the patch requires (Solid 5.3.1). -/
def pmodesOf (rq : Req) : List Mode := ((patchOf rq).map Patch.modes).getD []

/-- The resource a POST creates. -/
def childOf (pol : Policy) (st : St) (rq : Req) : Option Uri :=
  if rq.method = .POST ∧ rq.uri.isContainer ∧ (st.get? rq.uri).isSome
  then some (postChild pol st rq.uri rq) else none

/-- The access requirements of the request. -/
def needsOf (pol : Policy) (st : St) (rq : Req) : List Need :=
  reqNeeds st rq (childOf pol st rq) (pmodesOf rq)

/-- Root ACL resource test. -/
def isRootAcl (u : Uri) : Bool := u.aux == some .acl && u.subject.segs.isEmpty

/-- GET and HEAD (5.2, 5.5; WAC 3.2). -/
def actGet (st : St) (rq : Req) : Resp × St :=
  let u := rq.uri
  let hd := rq.method = .HEAD
  match u.aux with
  | some _ =>
    match st.auxGet? u with
    | some g =>
      match negotiate rq.accept with
      | none => (Resp.mk0 406, st)
      | some m => ({ Resp.mk0 200 with contentType := some m, graph := (if hd then none else some g) }, st)
    | none => (Resp.mk0 404, st)
  | none =>
    match st.get? u with
    | none => (Resp.mk0 404, st)
    | some r =>
      match st.repr u r with
      | some g =>
        match negotiate rq.accept with
        | none => (Resp.mk0 406, st)
        | some m => ({ Resp.mk0 200 with contentType := some m, graph := (if hd then none else some g) }, st)
      | none => ({ Resp.mk0 200 with contentType := some r.media, bytes := (if hd then none else some r.bytes) }, st)

/-- POST (5.1, 5.3). -/
def actPost (pol : Policy) (st : St) (rq : Req) : Resp × St :=
  let u := rq.uri
  if u.aux.isSome then (Resp.mk0 405, st) else
  match st.get? u, childOf pol st rq with
  | none, _ => (Resp.mk0 404, st)
  | some _, none => (Resp.mk0 405, st)
  | some _, some c =>
    match bodyRes { rq with uri := c } (st.clock + 1) with
    | none => (Resp.mk0 415, st)
    | some r =>
      if c.isContainer && (r.graph.getD []).any (protectedShape c) then (Resp.mk0 409, st)
      else ({ Resp.mk0 201 with location := some c.str }, { (st.put c r) with clock := st.clock + 1 })

/-- PUT (5.3). -/
def actPut (st : St) (rq : Req) : Resp × St :=
  let u := rq.uri
  match u.aux with
  | some _ =>
    match rq.body with
    | some (.rdf g) =>
      if isRootAcl u && !keepsControl g then (Resp.mk0 409, st)
      else (Resp.mk0 (if (st.auxGet? u).isSome then 204 else 201), st.putAux u g)
    | _ => (Resp.mk0 415, st)
  | none =>
    match bodyRes rq (st.clock + 1) with
    | none => (Resp.mk0 415, st)
    | some r =>
      if u.isContainer && (r.graph.getD []).any (protectedShape u) then (Resp.mk0 409, st)
      else if (newResources st u).any (fun x => x != u && (st.get? x.twin).isSome) then (Resp.mk0 409, st)
      else if u.isContainer && r.graph.isNone then (Resp.mk0 409, st)
      else
        let existed := (st.get? u).isSome
        let st1 := (st.mkIntermediates u).put u r
        (Resp.mk0 (if existed then 204 else 201), { st1 with clock := st.clock + 1 })

/-- PATCH with an N3 Patch (5.3.1). -/
def actPatch (st : St) (rq : Req) : Resp × St :=
  let u := rq.uri
  match patchOf rq with
  | some p =>
    match u.aux with
    | some _ =>
      match applyPatch (st.auxGet? u) p with
      | .err s => (Resp.mk0 s, st)
      | .ok g =>
        if isRootAcl u && !keepsControl g then (Resp.mk0 409, st)
        else (Resp.mk0 (if (st.auxGet? u).isSome then 204 else 201), st.putAux u g)
    | none =>
      let cur : Option Graph := match st.get? u with
        | some r => st.repr u r
        | none => none
      if (st.get? u).isSome && cur.isNone then (Resp.mk0 409, st) else
      if (newResources st u).any (fun x => x != u && (st.get? x.twin).isSome) then (Resp.mk0 409, st) else
      match applyPatch cur p with
      | .err s => (Resp.mk0 s, st)
      | .ok g =>
        let prot := if u.isContainer then st.protectedOf u else []
        if u.isContainer && !(Graph.eqvB (g.filter (protectedShape u)) prot) then (Resp.mk0 409, st)
        else
          let stored := if u.isContainer then g.filter (fun t => !protectedShape u t) else g
          let existed := (st.get? u).isSome
          let media := match st.get? u with | some r => r.media | none => "text/turtle"
          let st1 := (st.mkIntermediates u).put u ⟨some stored, "", media, st.clock + 1⟩
          (Resp.mk0 (if existed then 204 else 201), { st1 with clock := st.clock + 1 })
  | none => (Resp.mk0 415, st)

/-- DELETE (5.4). -/
def actDelete (st : St) (rq : Req) : Resp × St :=
  let u := rq.uri
  match u.aux with
  | some _ => if (st.auxGet? u).isSome then (Resp.mk0 204, st.delAux u) else (Resp.mk0 404, st)
  | none =>
    match st.get? u with
    | none => (Resp.mk0 404, st)
    | some _ =>
      if !(st.children u).isEmpty then
        ({ Resp.mk0 409 with bytes := some "The container is not empty.", contentType := some "text/plain" }, st)
      else (Resp.mk0 204, st.del u)

/-- Carry out an authorized request: status, content, Location, and the new state. -/
def act (pol : Policy) (st : St) (rq : Req) : Resp × St :=
  match rq.method with
  | .GET | .HEAD => actGet st rq
  | .OPTIONS => (Resp.mk0 204, st)
  | .POST => actPost pol st rq
  | .PUT => actPut st rq
  | .PATCH => actPatch st rq
  | .DELETE => actDelete st rq

/-- Pre-checks, then WAC authorization (5.3), then the operation. -/
def core (pol : Policy) (st : St) (rq : Req) : Resp × St :=
  match pre pol st rq with
  | some r => (r, st)
  | none =>
    if authorized pol.env st.aclStore ⟨rq.agent, rq.origin⟩ (needsOf pol st rq) then act pol st rq
    else (Resp.mk0 (denyStatus pol rq), st)

/-- Headers added to every response for a target in a storage: Link (WAC 3.1, Solid 4.1, 4.3),
Allow (5.2), Accept-Patch / Accept-Post / Accept-Put (5.2), WAC-Allow on GET and HEAD
(WAC 5.3.4, 6.1); then CORS (Solid 8.1). -/
def decorate (pol : Policy) (st : St) (rq : Req) (rs : Resp) : Resp :=
  let u := rq.uri
  let ins : Bool := !rq.insecure && (st.storageOf u).isSome
  let allow := if ins then allowedMethods st u else []
  withCors rq
    { rs with links := (if ins then linksFor pol st u else []), allow := allow,
              acceptPatch := (if allow.contains .PATCH then [n3MediaType] else []),
              acceptPost := (if allow.contains .POST then rdfMediaTypes ++ ["*/*"] else []),
              acceptPut := (if allow.contains .PUT then rdfMediaTypes ++ ["*/*"] else []),
              wacAllow := (if ins && (rq.method == .GET || rq.method == .HEAD) then
                some (renderWacAllow (grantedModes pol.env st.aclStore ⟨rq.agent, rq.origin⟩ u)
                  (grantedModes pol.env st.aclStore ⟨none, none⟩ u)) else none) }

/-- Serve one request: the response and the new state. -/
def serve (pol : Policy) (st : St) (rq : Req) : Resp × St :=
  let r := core pol st rq
  (decorate pol st rq r.1, r.2)

end Owl2Verify.SemWeb.Full.SolidWac
