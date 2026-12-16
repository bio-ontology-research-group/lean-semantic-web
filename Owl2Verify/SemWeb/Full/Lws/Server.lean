import Owl2Verify.SemWeb.Full.Lws.Store
/-!
  Owl2Verify.SemWeb.Full.Lws.Server

  Linked Web Storage Protocol 1.0 (W3C Working Draft 03 December 2026), Section 8 (with the
  parts of 5.1.2, 10.1.2 and 10.1.3 that shape responses): a request / response model of the
  HTTP binding, the linkset resource of 8.1.1 (RFC 9264 JSON form), and one executable
  reference server `serve` for the operations create (8.2), read (8.3), update (8.4), delete
  (8.5), metadata update (8.1.1, 8.4) and move (8.6).

  The MUST clauses themselves are predicates over any server transition, in `Lws.Clauses`;
  `serve` is one server, used to show that the clauses can be met together and to run the
  document's examples.

  Modelling notes.
  * HTTP/1.1 [rfc9112] is a parameter: a request or response is the record of the header
    fields and body the document speaks about, after parsing.  `Link` headers are parsed
    `Link` values; `Prefer` is a list of preference tokens; `Accept` is a list of media types
    with an optional `profile` parameter (q-values are not modelled).
  * The requesting agent is the result of authentication (Section 4, a parameter).
  * JSON Patch [RFC6902] on linksets and on resource content, identity generation, the
    identifiers assigned after a move by a server that does not preserve them, and timestamps
    are fields of `Policy`.
  * Range requests [RFC7233] are modelled for byte ranges (`ByteRange`, `resolveRanges`): the
    octets of a data resource are the characters of its stored content.  Conditional GET
    uses `If-None-Match` and `If-Modified-Since`; the date comparison of [RFC9110] is the
    field `Policy.notModifiedSince`.
-/

namespace Owl2Verify.SemWeb.Full.Lws

/-! ## HTTP request / response model -/

/-- HTTP methods used by the binding. -/
inductive Method where
  | GET | HEAD | POST | PUT | PATCH | DELETE | OPTIONS
  deriving DecidableEq, Repr

/-- A media type with its optional `profile` parameter (10.1.2). -/
structure MediaType where
  type : String
  profile : Option String := none
  deriving Repr

/-- Kernel-friendly equality of media types. -/
def MediaType.beq (a b : MediaType) : Bool :=
  strEq a.type b.type && (match a.profile, b.profile with
    | some x, some y => strEq x y
    | none, none => true
    | _, _ => false)

/-- 7.1 / 10.1: `application/ld+json; profile="https://www.w3.org/ns/lws/v1"`. -/
def lwsJsonLd : MediaType := ⟨"application/ld+json", some lwsProfile⟩

/-- A message body. -/
inductive Body where
  | none
  | text (s : String)
  | json (j : Json)
  deriving Repr

/-- RFC 7233 section 2.1 `byte-range-spec` / `suffix-byte-range-spec`: `first-last`, `first-`
and `-length`. -/
inductive ByteRange where
  | span (first : Nat) (last : Option Nat)
  | suffix (len : Nat)
  deriving DecidableEq, Repr

/-- An HTTP request, as far as the document's clauses observe it. -/
structure Req where
  method : Method
  target : String
  /-- the requesting agent established by authentication (Section 4); `none` when the request
  carries no valid credentials -/
  agent : Option Agent := none
  contentType : Option String := none
  body : Body := .none
  /-- `Link` request headers (8.2 "Clients MAY provide initial user-managed metadata ... by
  including one or more Link headers") -/
  links : List Link := []
  ifMatch : Option Nat := none
  ifNoneMatch : Option Nat := none
  /-- `If-Modified-Since` ([RFC9110] section 13.1.3), as a date-time string -/
  ifModifiedSince : Option String := none
  /-- `Range: bytes=...` ([RFC7233] section 3.1): the list of byte range specs -/
  range : Option (List ByteRange) := none
  /-- `Depth` (8.5 "Clients MUST use the Depth: infinity header to request for a recursive
  delete") -/
  depth : Option String := none
  /-- `Prefer` preference tokens (8.1.1, 8.4 `set-linkset`) -/
  prefer : List String := []
  accept : List MediaType := []
  /-- 8.2 "Identity hint: An optional suggestion for the new resource's identifier" -/
  hint : Option String := none
  deriving Repr

/-- An HTTP response, as far as the document's clauses observe it. -/
structure Resp where
  status : Nat
  links : List Link := []
  location : Option String := none
  contentLocation : Option String := none
  etag : Option Nat := none
  contentType : Option MediaType := none
  allow : List Method := []
  acceptPatch : List String := []
  wwwAuthenticate : Bool := false
  vary : Bool := false
  body : Body := .none
  /-- a 206 response: the satisfied ranges, as (first, last, octets) ([RFC7233] section 4.1:
  one `Content-Range` or the parts of a `multipart/byteranges` body) -/
  ranges : List (Nat × Nat × String) := []
  /-- the complete length of the representation of a 206 or 416 response (`Content-Range:
  bytes first-last/length`, `bytes */length`) -/
  completeLength : Option Nat := none
  deriving Repr

/-! ## Server policy: the choices and parameters of one server -/

/-- What one LWS server decides or delegates. -/
structure Policy where
  uri : UriSyntax
  /-- the URI of the linkset resource of a resource (8.1.1; e.g. the `.meta` suffix of the
  examples, or an opaque identifier as in the first example of 8.6) -/
  linksetOf : String → String
  /-- 8.2 "Identity generation": the identifier for a new resource in a container, from the
  state, the container, the identity hint and the kind -/
  mint : Store → String → Option String → ResKind → String
  /-- Section 4: the access decision (parameter, LWS10-OAUTH) -/
  auth : Option Agent → Operation → String → Bool
  /-- 5.1.3 / 8.6: which moves the server allows, and whether it preserves identifiers -/
  move : MoveSupport
  /-- 8.6: the new identifier of a resource of a moved subtree, from its old identifier, the old
  parent and the destination of the moved resource (used only when identifiers are not
  preserved) -/
  relocate : String → String → String → String
  /-- 8.5 "Servers MAY support recursive deletion" -/
  recursiveDelete : Bool
  /-- 8.1.1 "Servers MAY support PUT" on linkset resources -/
  linksetPut : Bool
  /-- 8.4 "This behavior is OPTIONAL for servers": combined content and linkset update -/
  setLinkset : Bool
  /-- 8.4 "Servers that do not support combined updates MUST ignore the preference or respond
  with 501": `true` = respond 501 -/
  setLinkset501 : Bool
  /-- 8.5 / 8.7: "MAY respond with 404 Not Found instead of 403 Forbidden" -/
  hideExistence : Bool
  /-- 8.6 "servers MAY require a conditional request and reject an unconditional one with 428" -/
  requireConditional : Bool
  /-- RFC 6902 JSON Patch applied to a JSON document (parameter) -/
  jsonPatch : Json → Json → Option Json
  /-- a JSON Patch applied to the content of a data resource in a given media type (8.4,
  parameter) -/
  contentPatch : String → String → Json → Option String
  /-- link relations a client may set in the linkset (8.1.1 "Servers MAY restrict
  modifications to specific links"); `up` is governed by `move` instead -/
  clientModifiable : String → Bool
  /-- 10.1.3: page size for container listings, if the server paginates -/
  pageSize : Option Nat
  /-- 10.1.3.2: the (opaque) URI of page `n` (0-based) of a container listing -/
  pageUri : String → Nat → String
  /-- the date-time string of a clock value (7.1.2 `modified`) -/
  timestamp : Nat → String
  /-- 9.1: the notification service, if any: endpoint and supported subscription types -/
  notification : Option (String × List String)
  /-- [RFC9110] section 13.1.3: whether a resource last modified at the first date-time is
  "not modified since" the second (the HTTP-date comparison; a parameter) -/
  notModifiedSince : String → String → Bool := fun _ _ => false

/-! ## Storage description served at the storage URI (5.1.2, 5.1.3, 5.1.4, 9.1) -/

/-- The storage description the reference server serves: `@context` (5.1.5), `id`, `type`
(5.1.1), a `MoveResource` capability exactly when moves are allowed (5.1.3, 8.6), the
`StorageRoot` service (5.1.4) and the notification service if any (9.1). -/
def storageDescription (pol : Policy) (s : Store) : Json :=
  let caps : List Json :=
    if pol.move.dataResources || pol.move.containers then
      [.obj [("type", .str "MoveResource"),
        ("appliesTo", .arr ((if pol.move.dataResources then [Json.str "DataResource"] else []) ++
          (if pol.move.containers then [Json.str "Container"] else []))),
        ("preservesIdentifier", .bool pol.move.preservesId)]]
    else []
  let notif : List Json :=
    match pol.notification with
    | some (e, ts) => [.obj [("type", .str "NotificationService"), ("serviceEndpoint", .str e),
        ("subscriptionType", .arr (ts.map Json.str))]]
    | none => []
  .obj ([("@context", ctxCidLws), ("id", .str s.storage), ("type", .str "Storage")] ++
    (if caps.isEmpty then [] else [("capability", .arr caps)]) ++
    [("service", .arr (.obj [("type", .str "StorageRoot"), ("serviceEndpoint", .str s.root)] ::
      notif))])

/-! ## Linkset resources (8.1.1) -/

/-- 8.1.1 / 8.2: `application/linkset+json`. -/
def linksetMedia : String := "application/linkset+json"

/-- 8.1.1 / 8.6: `application/json-patch+json`. -/
def jsonPatchMedia : String := "application/json-patch+json"

/-- Relations that only the server manages (8.1.1 "System Managed ... Includes linkset, type";
8.6 "server-managed links such as linkset and type"). -/
def systemRels : List String := ["linkset", "type"]

/-- The server-managed metadata links of a resource, as sent in `Link` headers (8.2, 8.3):
`linkset` (with `type="application/linkset+json"`), `up` (non-root), `type`, and the storage
link of 5.1.2. -/
def metaLinks (pol : Policy) (s : Store) (r : Res) : List Link :=
  [⟨pol.linksetOf r.uri, "linkset", [("type", linksetMedia)]⟩] ++
  (match r.parent with | some p => [⟨p, "up", []⟩] | none => []) ++
  [⟨r.kind.iri, "type", []⟩, ⟨s.storage, storageRel, []⟩]

/-- All links of a resource's linkset: server-managed ones and user-managed ones (8.1.1). -/
def allLinks (pol : Policy) (r : Res) : List Link :=
  [⟨pol.linksetOf r.uri, "linkset", [("type", linksetMedia)]⟩] ++
  (match r.parent with | some p => [⟨p, "up", []⟩] | none => []) ++
  [⟨r.kind.iri, "type", []⟩] ++ r.userLinks

/-- The distinct relation types of a list of links, in order of first occurrence. -/
def relsOf : List Link → List String
  | [] => []
  | l :: ls => let rest := relsOf ls; if strIn l.rel rest then l.rel :: rest.filter (fun x => !strEq x l.rel) else l.rel :: rest

/-- A target object of RFC 9264 (`{"href": ..., attributes...}`). -/
def targetObj (l : Link) : Json := .obj (("href", .str l.target) :: l.attrs.map (fun (k, v) => (k, .str v)))

/-- 8.1.1 "a server MUST make metadata links available as a standalone resource according to
[RFC9264]": the JSON linkset document of a resource (one link context, anchored at the
resource). -/
def linksetJson (pol : Policy) (r : Res) : Json :=
  let ls := allLinks pol r
  .obj [("linkset", .arr [.obj (("anchor", .str r.uri) ::
    (relsOf ls).map (fun rel => (rel, .arr ((linksOf ls rel).map targetObj))))])]

/-- Read one RFC 9264 target object back as a link of relation `rel`. -/
def parseTarget (rel : String) (t : Json) : Option Link :=
  match t with
  | .obj kvs => match t.getStr? "href" with
    | some h => some ⟨h, rel, kvs.filterMap (fun (k, v) =>
        if strEq k "href" then none else match v with | .str x => some (k, x) | _ => none)⟩
    | none => none
  | _ => none

/-- Read a JSON linkset document with one link context: its anchor and links (`none` if the
document is not of that shape). -/
def parseLinkset (j : Json) : Option (String × List Link) :=
  match j.get? "linkset" with
  | some (.arr [.obj kvs]) =>
    match (Json.obj kvs).getStr? "anchor" with
    | some a =>
      let links := kvs.flatMap (fun (k, v) =>
        if strEq k "anchor" then [] else match v with
          | .arr ts => ts.filterMap (parseTarget k)
          | _ => [])
      some (a, links)
    | none => none
  | _ => none

/-! ## State updates -/

/-- Update the resource with URI `u`. -/
def Store.upd (s : Store) (u : String) (f : Res → Res) : Store :=
  { s with res := s.res.map (fun r => if strEq r.uri u then f r else r) }

/-- Remove `x` from a list of strings. -/
def strRemove (x : String) (l : List String) : List String := l.filter (fun y => !strEq y x)

/-- Touch a container: new entity tag and modification time (its listing changed). -/
def Store.touch (s : Store) (pol : Policy) (u : String) : Store :=
  s.upd u (fun r => { r with etag := s.clock, modified := pol.timestamp s.clock })

/-- Advance the clock. -/
def Store.tick (s : Store) : Store := { s with clock := s.clock + 1 }

/-- Log an event. -/
def Store.log (s : Store) (e : Event) : Store := { s with events := s.events ++ [e] }

/-! ## Common responses -/

/-- 8.7 Unknown Requester / Not Permitted: 401 with `WWW-Authenticate` when no valid
credentials were provided, 403 when the identity is known, or 404 when the server does not
reveal existence (8.5, 8.7). -/
def deny (pol : Policy) (q : Req) : Resp :=
  match q.agent with
  | none => { status := 401, wwwAuthenticate := true }
  | some _ => if pol.hideExistence then { status := 404 } else { status := 403 }

/-- Does the request carry the client's user links only (server-managed relations dropped)?
8.2 "Server-managed metadata ... MUST NOT be overridden by client-provided links". -/
def clientLinks (pol : Policy) (ls : List Link) : List Link :=
  ls.filter (fun l => !strIn l.rel systemRels && !strEq l.rel "up" && pol.clientModifiable l.rel)

/-! ## Read (8.3), with content negotiation (10.1.2) and pagination (10.1.3) -/

/-- 10.1.2: does the `Accept` list admit the LWS JSON-LD media type?  An empty list, `*/*`,
`application/*`, `application/ld+json` without a profile, or with the LWS profile, admits it. -/
def acceptsLwsJsonLd (acc : List MediaType) : Bool :=
  acc.isEmpty || acc.any (fun m =>
    strEq m.type "*/*" || strEq m.type "application/*" ||
    (strEq m.type "application/ld+json" &&
      match m.profile with | none => true | some p => strEq p lwsProfile))

/-- Number of pages of a listing of `n` items with page size `k` (at least one page). -/
def numPages (n k : Nat) : Nat := if k = 0 then 1 else max 1 ((n + k - 1) / k)

/-- 10.1.3.2: the pagination links of page `i` of `np` pages: `first` always, `last`, `next`
unless on the last page, `prev` unless on the first page. -/
def pageLinks (pol : Policy) (c : String) (i np : Nat) : List Link :=
  [⟨pol.pageUri c 0, "first", []⟩, ⟨pol.pageUri c (np - 1), "last", []⟩] ++
  (if i + 1 < np then [⟨pol.pageUri c (i + 1), "next", []⟩] else []) ++
  (if 0 < i then [⟨pol.pageUri c (i - 1), "prev", []⟩] else [])

/-- 8.3 GET / HEAD on a container: the listing (6.5: every resource the client may read; the
reference server lists exactly those), paginated when the policy says so (10.1.3), in the LWS
JSON-LD media type (10.1.2; the reference server produces no other RDF media type, so it
answers 406 when the client does not admit it). -/
def readContainer (pol : Policy) (s : Store) (q : Req) (r : Res) (page : Nat) : Resp :=
  if !acceptsLwsJsonLd q.accept then { status := 406, vary := true }
  else
    let visible := r.items.filter (fun u => pol.auth q.agent .read u)
    let (items, plinks) : List String × List Link :=
      match pol.pageSize with
      | some k =>
        if visible.length ≤ k then (visible, [])
        else
          let np := numPages visible.length k
          ((visible.drop (page * k)).take k, pageLinks pol r.uri page np)
      | none => (visible, [])
    { status := 200, links := metaLinks pol s r ++ plinks, etag := some r.etag,
      contentType := some lwsJsonLd, vary := true,
      body := if q.method == .HEAD then .none
        else .json (containerRepPage s r.uri visible.length items) }

/-- [RFC7233] section 2.1: the inclusive octet interval a range spec selects in a
representation of `len` octets; `none` when the spec is unsatisfiable (first octet beyond the
end, or a zero-length suffix or an empty representation). -/
def ByteRange.resolve (len : Nat) : ByteRange → Option (Nat × Nat)
  | .span f none => if f < len then some (f, len - 1) else none
  | .span f (some l) => if f < len then some (f, min l (len - 1)) else none
  | .suffix n => if n = 0 || len = 0 then none else some (len - min n len, len - 1)

/-- [RFC7233] section 2.1: a `first-last` spec with `last < first` is invalid and the whole
`Range` header is ignored. -/
def ByteRange.valid : ByteRange → Bool
  | .span f (some l) => f ≤ l
  | _ => true

/-- The satisfiable intervals of a `Range` header value on `len` octets: `none` if the header
is ignored (an invalid spec), `some []` if no spec is satisfiable (416), else the intervals
([RFC7233] sections 3.1, 4.1, 4.4). -/
def resolveRanges (len : Nat) (specs : List ByteRange) : Option (List (Nat × Nat)) :=
  if specs.isEmpty || !specs.all ByteRange.valid then none
  else some (specs.filterMap (ByteRange.resolve len))

/-- The octets `first` to `last` of the stored content. -/
def sliceContent (c : String) (first last : Nat) : String :=
  String.ofList ((c.toList.drop first).take (last + 1 - first))

/-- 8.3 GET / HEAD of a data resource: 200 with the content, or, for a `Range` request
([RFC7233]), 206 with the satisfied ranges, 416 when none is satisfiable; an invalid `Range`
header is ignored. -/
def readData (pol : Policy) (s : Store) (q : Req) (r : Res) : Resp :=
  let full : Resp :=
    { status := 200, links := metaLinks pol s r, etag := some r.etag,
      contentType := some ⟨r.format, none⟩,
      body := if q.method == .HEAD then .none else .text r.content }
  match (if q.method == .GET then q.range else none) with
  | none => full
  | some specs =>
    match resolveRanges r.content.length specs with
    | none => full
    | some [] => { status := 416, etag := some r.etag, completeLength := some r.content.length }
    | some rs =>
      { status := 206, links := metaLinks pol s r, etag := some r.etag,
        contentType := some ⟨r.format, none⟩, completeLength := some r.content.length,
        ranges := rs.map (fun x => (x.1, x.2, sliceContent r.content x.1 x.2)) }

/-- 8.3 GET / HEAD on a resource. -/
def readResource (pol : Policy) (s : Store) (q : Req) (r : Res) : Resp :=
  if !pol.auth q.agent .read r.uri then deny pol q
  else if q.ifNoneMatch == some r.etag then { status := 304, etag := some r.etag }
  else if q.ifNoneMatch.isNone && (match q.ifModifiedSince with
      | some d => pol.notModifiedSince r.modified d
      | none => false) then { status := 304, etag := some r.etag }
  else match r.kind with
    | .dataResource => readData pol s q r
    | .container => readContainer pol s q r 0

/-! ## Create (8.2) -/

/-- 8.2 POST to a container: create a data resource or (with `Link: <lws#Container>;
rel="type"`) a container. -/
def create (pol : Policy) (s : Store) (q : Req) (c : Res) : Resp × Store :=
  if c.kind != .container then ({ status := 405, allow := [.GET, .HEAD, .PUT, .PATCH, .DELETE] }, s)
  else if !pol.auth q.agent .create c.uri then (deny pol q, s)
  else
    let kind : ResKind := if hasLink q.links "type" (lws "Container") then .container else .dataResource
    match kind, q.contentType with
    | .dataResource, none => ({ status := 400 }, s)
    | _, ct =>
      let u := pol.mint s c.uri q.hint kind
      if s.has u || strEq u s.storage then ({ status := 409 }, s)
      else
        let content := match q.body with | .text t => t | _ => ""
        let nr : Res := { uri := u, kind := kind, parent := some c.uri,
                          content := if kind == .dataResource then content else "",
                          format := if kind == .dataResource then ct.getD "" else "",
                          userLinks := clientLinks pol q.links, modified := pol.timestamp s.clock,
                          etag := s.clock, metaEtag := s.clock }
        let s1 := { s with res := s.res ++ [nr] }
        let s2 := (s1.upd c.uri (fun p => { p with items := p.items ++ [u] })).touch pol c.uri
        let s3 := (s2.log { kind := "Create", object := u, objKind := kind, target := some c.uri,
                            actor := q.agent }).tick
        ({ status := 201, location := some u,
           links := [⟨pol.linksetOf u, "linkset", [("type", linksetMedia)]⟩, ⟨c.uri, "up", []⟩,
             ⟨kind.iri, "type", []⟩] }, s3)

/-! ## Update (8.4) -/

/-- 8.4 `Prefer: set-linkset` handling on PUT / PATCH of a resource: `none` = no linkset
change; `some none` = 501; `some (some ls)` = the new user links. -/
def setLinksetRequest (pol : Policy) (q : Req) (r : Res) : Option (Option (List Link)) :=
  if !strIn "set-linkset" q.prefer then none
  else if !pol.setLinkset then (if pol.setLinkset501 then some none else none)
  else some (some (r.userLinks.filter (fun l => !pol.clientModifiable l.rel) ++
    clientLinks pol q.links))

/-- 8.4 PUT / PATCH on a data resource ("modifications to the resource content only, with no
default impact on the associated linkset resource"). -/
def update (pol : Policy) (s : Store) (q : Req) (r : Res) : Resp × Store :=
  if r.kind != .dataResource then ({ status := 405, allow := [.GET, .HEAD, .POST, .DELETE] }, s)
  else if !pol.auth q.agent .update r.uri then (deny pol q, s)
  else if q.ifMatch.isSome && q.ifMatch != some r.etag then ({ status := 412 }, s)
  else
    let newContent : Option (String × String) :=
      match q.method with
      | .PUT => match q.contentType, q.body with
        | some ct, .text t => some (t, ct)
        | some ct, .none => some ("", ct)
        | _, _ => none
      | _ => match q.contentType, q.body with
        | some ct, .json p => if strEq ct jsonPatchMedia then
            (pol.contentPatch r.format r.content p).map (fun t => (t, r.format)) else none
        | _, _ => none
    match newContent with
    | none =>
      (if q.method == .PATCH && q.contentType != some jsonPatchMedia then { status := 415 }
       else if q.method == .PATCH then { status := 409 } else { status := 400 }, s)
    | some (t, ct) =>
      match setLinksetRequest pol q r with
      | some none => ({ status := 501 }, s)
      | sl =>
        let s1 := s.upd r.uri (fun x => { x with content := t, format := ct, etag := s.clock,
                                                 modified := pol.timestamp s.clock,
                                                 userLinks := match sl with | some (some ls) => ls | _ => x.userLinks,
                                                 metaEtag := match sl with | some (some _) => s.clock | _ => x.metaEtag })
        let s2 := (s1.log { kind := "Update", object := r.uri, objKind := r.kind,
                            actor := q.agent }).tick
        ({ status := 204, etag := some s.clock }, s2)

/-! ## Delete (8.5) -/

/-- Remove a set of resources and their entries in their parents' `items`. -/
def Store.removeAll (s : Store) (us : List String) : Store :=
  let keep := s.res.filter (fun r => !strIn r.uri us)
  { s with res := keep.map (fun r => { r with items := r.items.filter (fun u => !strIn u us) }) }

/-- 8.5 DELETE: non-recursive by default (409 on a non-empty container), recursive with
`Depth: infinity` when supported and authorized for every contained resource.  The storage
root is never deleted (409, Observation 9). -/
def delete (pol : Policy) (s : Store) (q : Req) (r : Res) : Resp × Store :=
  if !pol.auth q.agent .delete r.uri then (deny pol q, s)
  else if q.ifMatch.isSome && q.ifMatch != some r.etag then ({ status := 412 }, s)
  else if strEq r.uri s.root then ({ status := 409 }, s)
  else
    let recursive := q.depth == some "infinity"
    let subtree := s.descendants r.uri
    if !r.items.isEmpty && !recursive then ({ status := 409 }, s)
    else if !r.items.isEmpty && !pol.recursiveDelete then ({ status := 409 }, s)
    else if !subtree.all (fun u => pol.auth q.agent .delete u) then (deny pol q, s)
    else
      let gone := r.uri :: subtree
      let evs : List Event := gone.filterMap (fun u => (s.find? u).map (fun x =>
        { kind := "Delete", object := u, objKind := x.kind, origin := x.parent, actor := q.agent }))
      let s1 := s.removeAll gone
      let s2 := match r.parent with | some p => s1.touch pol p | none => s1
      ({ status := 204 }, { s2 with events := s2.events ++ evs }.tick)

/-! ## Metadata update and move (8.1.1, 8.4, 8.6) -/

/-- Apply a rename map to every identifier of the state (8.6 for servers that do not preserve
identifiers). -/
def Store.rename (s : Store) (ren : String → String) : Store :=
  let f : Res → Res := fun r =>
    { r with uri := ren r.uri, parent := r.parent.map ren, items := r.items.map ren }
  { s with res := s.res.map f }

/-- 8.6 "Effect on containment": move resource `r` (with its subtree) under `dest`. -/
def doMove (pol : Policy) (s : Store) (q : Req) (r : Res) (oldP dest : String)
    (newUser : List Link) : Resp × Store :=
  let s1 := s.upd oldP (fun p => { p with items := strRemove r.uri p.items })
  let s2 := s1.upd dest (fun p => { p with items := p.items ++ [r.uri] })
  let s3 := (s2.upd r.uri (fun x => { x with parent := some dest, userLinks := newUser,
                                             metaEtag := s.clock })).touch pol oldP |>.touch pol dest
  if pol.move.preservesId then
    let s4 := (s3.log { kind := "Move", object := r.uri, objKind := r.kind, origin := some oldP,
                        target := some dest, actor := q.agent }).tick
    ({ status := 204, etag := some s.clock, links := [⟨dest, "up", []⟩] }, s4)
  else
    let subtree := r.uri :: s.descendants r.uri
    let ren : String → String := fun u => if strIn u subtree then pol.relocate u oldP dest else u
    let s4 := s3.rename ren
    let newU := ren r.uri
    let s5 := ({ s4 with moved := s4.moved ++ subtree.map (fun u => (u, ren u)) ++
                         subtree.map (fun u => (pol.linksetOf u, pol.linksetOf (ren u))) }.log
      { kind := "Move", object := newU, objKind := r.kind, origin := some oldP,
        target := some dest, actor := q.agent }).tick
    let body := match s5.find? newU with
      | some nr => Body.json (linksetJson pol nr)
      | none => Body.none
    ({ status := 200, contentType := some ⟨linksetMedia, none⟩,
       contentLocation := some (pol.linksetOf newU), etag := some s.clock, body := body }, s5)

/-- 8.1.1 / 8.6: apply a new set of links for resource `r` (from a PUT or PATCH of its
linkset).  Links the client is not permitted to modify are preserved; a change of the `up`
target is a move, checked against 8.6 and 6.3. -/
def linksetUpdate (pol : Policy) (s : Store) (q : Req) (r : Res) (newLinks : List Link) :
    Resp × Store :=
  let ups := linksOf newLinks "up"
  let newUser := r.userLinks.filter (fun l => !pol.clientModifiable l.rel) ++ clientLinks pol newLinks
  match r.parent, ups with
  | none, [] =>
    let s1 := (s.upd r.uri (fun x => { x with userLinks := newUser, metaEtag := s.clock })).log
      { kind := "Update", object := r.uri, objKind := r.kind, actor := q.agent }
    ({ status := 204, etag := some s.clock }, s1.tick)
  | none, _ :: _ => ({ status := 409 }, s)
  | some _, [] => ({ status := 409 }, s)
  | some _, _ :: _ :: _ => ({ status := 409 }, s)
  | some oldP, [u] =>
    let dest := u.target
    if strEq dest oldP then
      let s1 := (s.upd r.uri (fun x => { x with userLinks := newUser, metaEtag := s.clock })).log
        { kind := "Update", object := r.uri, objKind := r.kind, actor := q.agent }
      ({ status := 204, etag := some s.clock }, s1.tick)
    else if r.kind == .dataResource && !pol.move.dataResources then ({ status := 409 }, s)
    else if r.kind == .container && !pol.move.containers then ({ status := 409 }, s)
    else if !s.isContainer dest then ({ status := 409 }, s)
    else if strEq dest r.uri || s.isDescendant dest r.uri then ({ status := 409 }, s)
    else if !(pol.auth q.agent .delete r.uri &&
        (s.descendants r.uri).all (fun d => pol.auth q.agent .delete d) &&
        pol.auth q.agent .create dest) then (deny pol q, s)
    else doMove pol s q r oldP dest newUser

/-- 8.1.1: requests on the linkset resource of `r`. -/
def serveLinkset (pol : Policy) (s : Store) (q : Req) (r : Res) : Resp × Store :=
  let allow : List Method := [.GET, .HEAD, .PATCH] ++ (if pol.linksetPut then [.PUT] else [])
  match q.method with
  | .GET | .HEAD =>
    if !pol.auth q.agent .read r.uri then (deny pol q, s)
    else ({ status := 200, etag := some r.metaEtag, contentType := some ⟨linksetMedia, none⟩,
            allow := allow, acceptPatch := [jsonPatchMedia],
            body := if q.method == .HEAD then .none else .json (linksetJson pol r) }, s)
  | .PATCH | .PUT =>
    if q.method == .PUT && !pol.linksetPut then ({ status := 405, allow := allow }, s)
    else if q.method == .PATCH && q.contentType != some jsonPatchMedia then
      ({ status := 415, acceptPatch := [jsonPatchMedia] }, s)
    else if q.ifMatch.isSome && q.ifMatch != some r.metaEtag then ({ status := 412 }, s)
    else if pol.requireConditional && q.ifMatch.isNone then ({ status := 428 }, s)
    else if !pol.auth q.agent .update r.uri then (deny pol q, s)
    else
      let doc : Option Json := match q.method, q.body with
        | .PATCH, .json p => pol.jsonPatch (linksetJson pol r) p
        | .PUT, .json d => some d
        | _, _ => none
      match doc with
      | none => ({ status := 409 }, s)
      | some d => match parseLinkset d with
        | none => ({ status := 400 }, s)
        | some (a, ls) => if !strEq a r.uri then ({ status := 409 }, s)
          else linksetUpdate pol s q r ls
  | _ => ({ status := 405, allow := allow }, s)

/-! ## Dispatch -/

/-- Requests on a resource of the storage. -/
def serveResource (pol : Policy) (s : Store) (q : Req) (r : Res) : Resp × Store :=
  match q.method with
  | .GET | .HEAD => (readResource pol s q r, s)
  | .POST => create pol s q r
  | .PUT | .PATCH => update pol s q r
  | .DELETE => delete pol s q r
  | .OPTIONS => ({ status := 204, allow := [.GET, .HEAD, .POST, .PUT, .PATCH, .DELETE] }, s)

/-- Find the resource whose linkset resource is `u`. -/
def linksetTarget (pol : Policy) (s : Store) (u : String) : Option Res :=
  s.res.find? (fun r => strEq (pol.linksetOf r.uri) u)

/-- Find a container and page index whose page URI is `u` (10.1.3.3 "direct access to specific
pages via the pagination URIs"). -/
def pageTarget (pol : Policy) (s : Store) (u : String) : Option (Res × Nat) :=
  match pol.pageSize with
  | none => none
  | some k =>
    (s.res.filterMap (fun r =>
      if r.kind != .container then none
      else
        let np := numPages r.items.length k
        ((List.range np).find? (fun i => strEq (pol.pageUri r.uri i) u)).map (fun i => (r, i)))).head?

/-- The reference server: one step of an LWS server on a request. -/
def serve (pol : Policy) (s : Store) (q : Req) : Resp × Store :=
  if strEq q.target s.storage && (!s.has q.target || !q.accept.any (fun m => m.beq lwsJsonLd)) then
    -- 5.1.2: "Requests for the storage URI MUST return a document that conforms to the storage
    -- description resource data model with a media type of application/cid"
    match q.method with
    | .GET | .HEAD => ({ status := 200, contentType := some ⟨cidMediaType, none⟩,
                         links := [⟨s.storage, storageRel, []⟩],
                         body := if q.method == .HEAD then .none else .json (storageDescription pol s) }, s)
    | _ => ({ status := 405, allow := [.GET, .HEAD] }, s)
  else match s.find? q.target with
  | some r => serveResource pol s q r
  | none => match linksetTarget pol s q.target with
    | some r => serveLinkset pol s q r
    | none => match pageTarget pol s q.target with
      | some (c, i) =>
        if q.method == .GET || q.method == .HEAD then
          if !pol.auth q.agent .read c.uri then (deny pol q, s)
          else (readContainer pol s q c i, s)
        else ({ status := 405, allow := [.GET, .HEAD] }, s)
      | none => match s.moved.find? (fun p => strEq p.1 q.target) with
        | some (_, n) => ({ status := 301, location := some n }, s)
        | none => ({ status := 404 }, s)

end Owl2Verify.SemWeb.Full.Lws
