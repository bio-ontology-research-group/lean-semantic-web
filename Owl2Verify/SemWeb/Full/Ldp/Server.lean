import Owl2Verify.SemWeb.Full.Ldp.Core
/-!
  Owl2Verify.SemWeb.Full.Ldp.Server

  Linked Data Platform 1.0, Sections 4 and 5 as a state model of a server with executable
  operations: resources with their graphs, interaction models and containment; the HTTP
  methods GET, HEAD, OPTIONS, POST, PUT, PATCH, DELETE; containment triples and membership
  triples maintained as the clauses require (5.2.3.2, 5.4.2.1, 5.5.2.1, 5.2.5.1, 5.2.5.2,
  5.4.3.1); content negotiation (4.3.2); `Prefer` preferences (7.2); response headers
  (4.2.1.3, 4.2.1.4, 4.2.1.6, 4.2.8.2, 4.2.7.1, 5.2.3.13, 5.2.3.12).

  What is a parameter (`Policy`): which optional methods the server supports, which models it
  can create, the URI minting function, relative-reference resolution (RFC 3987), the
  server's own acceptance constraint on content (4.2.4.3, 4.2.4.4), the patch semantics
  (carried by the request).  Turtle / JSON-LD parsing is outside the model (request entities
  are already RDF graphs).

  State model.  A hosted resource records its stored RDF graph (which holds the containment
  triples of a container), the membership triples its container maintains (`members`, for
  LDPCs), its container (`parent`) and the member-derived URI recorded at creation.  The
  representation of an LDPC is computed from the state (`parts`, `select`).
-/

namespace Owl2Verify.SemWeb.Full.Ldp

/-! ## Container configuration read from the container's triples (5.4.1.3 to 5.5.1.2) -/

/-- The configuration of a Direct or Indirect Container: the membership-constant-URI
(5.4.1.3), the membership predicate and the pattern (5.4.1.4, 5.4.1.4.1, 5.4.1.4.2:
`memberOf = false` is the pattern ( membership-constant-URI , membership-predicate ,
member-derived-URI ), `memberOf = true` the pattern ( member-derived-URI ,
membership-predicate , membership-constant-URI )), and the inserted-content-relation
(5.4.1.5, 5.5.1.2). -/
structure Config where
  mr : String
  rel : String
  memberOf : Bool
  icr : String
  deriving DecidableEq, Repr

/-- The membership triple for a member-derived URI under this configuration (Section 2,
"Membership triples": the two patterns). -/
def Config.triple (cf : Config) (m : String) : Triple :=
  if cf.memberOf then tri m cf.rel cf.mr else tri cf.mr cf.rel m

/-- Does a triple have the shape of a membership triple of this configuration? -/
def Config.shape (cf : Config) (t : Triple) : Bool :=
  if cf.memberOf then decide (t.p = cf.rel ∧ t.o = .iri cf.mr)
  else decide (t.s = .iri cf.mr ∧ t.p = cf.rel)

/-- The member-derived URI of a membership triple of this configuration. -/
def Config.memberOfTriple (cf : Config) (t : Triple) : Option String :=
  if cf.shape t then
    match (if cf.memberOf then t.s else t.o) with
    | .iri m => some m
    | _ => none
  else none

/-- A single IRI-valued object. -/
def single? : List Term → Option String
  | [Term.iri x] => some x
  | _ => none

/-- 5.4.1.5 and 5.5.1.2: finish the configuration with the inserted-content-relation. A
Direct Container behaves as if it had `ldp:insertedContentRelation ldp:MemberSubject`
(only that value may appear); an Indirect Container has exactly one triple. -/
def finishCfg (m : Model) (c : String) (g : Graph) (mr rel : String) (mo : Bool) :
    Option Config :=
  match m with
  | .direct =>
    if (objs g c V.insertedContentRelation).all (fun o => decide (o = .iri V.MemberSubject))
    then some ⟨mr, rel, mo, V.MemberSubject⟩ else none
  | .indirect =>
    match single? (objs g c V.insertedContentRelation) with
    | some i => some ⟨mr, rel, mo, i⟩
    | none => none
  | _ => none

/-- 5.4.1.4: the membership predicate and the pattern, from the objects of the container's
`ldp:hasMemberRelation` and `ldp:isMemberOfRelation` triples: exactly one triple of the two
predicates, with an IRI object (`false`: pattern of 5.4.1.4.1, `true`: pattern of 5.4.1.4.2). -/
def relOf : List Term → List Term → Option (String × Bool)
  | [Term.iri r], [] => some (r, false)
  | [], [Term.iri r] => some (r, true)
  | _, _ => none

/-- 5.4.1.3, 5.4.1.4 (with 5.4.1.4.1 and 5.4.1.4.2), 5.4.1.5, 5.5.1.2: read the configuration
of the container `c` of model `m` from its graph `g`; `none` when the graph does not satisfy
the clauses (not exactly one `ldp:membershipResource` triple, not exactly one of
`ldp:hasMemberRelation` / `ldp:isMemberOfRelation`, and for an Indirect Container not exactly
one `ldp:insertedContentRelation`), and for models without membership. -/
def readConfig (m : Model) (c : String) (g : Graph) : Option Config :=
  match m with
  | .direct | .indirect =>
    (single? (objs g c V.membershipResource)).bind fun mr =>
      (relOf (objs g c V.hasMemberRelation) (objs g c V.isMemberOfRelation)).bind fun p =>
        finishCfg m c g mr p.1 p.2
  | _ => none

/-- The container's graph satisfies the representation clauses of its model (a Basic
Container has none beyond the containment triples; models that are not containers none). -/
def containerWf (m : Model) (c : String) (g : Graph) : Bool :=
  match m with
  | .direct | .indirect => (readConfig m c g).isSome
  | _ => true

/-- 5.4.1.5 / 5.5.1.2: the member-derived URI of a created resource `u` with the request's
(resolved) graph `g`: the new URI for `ldp:MemberSubject`; otherwise the object of the triple
whose predicate is the inserted-content-relation `ICR` (`none` unless there is exactly one
such triple: "LDP does not define the behavior when more than one triple containing the
predicate P is present"). -/
def memberDerived (cf : Config) (u : String) (g : Graph) : Option String :=
  if cf.icr = V.MemberSubject then some u
  else
    match (g.filter (fun t => decide (t.p = cf.icr))).map (·.o) with
    | [Term.iri x] => some x
    | _ => none

/-- A triple whose subject is the container and whose predicate is `ldp:contains`. -/
def containmentShape (c : String) (t : Triple) : Bool :=
  decide (t.s = .iri c ∧ t.p = V.contains)

/-! ## State -/

/-- A hosted resource. -/
structure Res where
  uri : String
  model : Model
  /-- stored RDF state (LDP-RS); for an LDPC it holds the containment triples. -/
  graph : Graph := []
  /-- LDP-NR content. -/
  body : String := ""
  media : MediaType := ⟨"application", "octet-stream"⟩
  /-- entity tag: changes with every modification of the representation (4.2.1.3). -/
  etag : Nat := 0
  /-- the LDPC that created this resource (containment). -/
  parent : Option String := none
  /-- the member-derived URI recorded when the resource was created (5.4.1.5). -/
  memberUri : Option String := none
  /-- an LDP-RS created for this LDP-NR (5.2.3.12). -/
  describedBy : Option String := none
  /-- the membership triples the LDPC maintains (Section 2, "Membership triples"). -/
  members : Graph := []
  deriving DecidableEq, Repr

/-- The state of an LDP server. `used` lists every URI ever assigned (5.2.3.11, 5.2.4.2,
6.1.2: servers SHOULD NOT re-use URIs). -/
structure Server where
  res : List Res
  used : List String
  next : Nat
  clock : Nat
  deriving DecidableEq, Repr

/-- The empty server. -/
def Server.empty : Server := ⟨[], [], 0, 0⟩

/-- Find a hosted resource. -/
def Server.get? (σ : Server) (u : String) : Option Res := σ.res.find? (fun r => decide (r.uri = u))

/-- The configuration of a resource read from its stored graph. -/
def Res.cfg (r : Res) : Option Config := readConfig r.model r.uri r.graph

/-- The membership triples of the containers whose membership-constant-URI is `u`. -/
def memberTriplesFor (σ : Server) (u : String) : Graph :=
  σ.res.flatMap (fun d =>
    match d.cfg with
    | some cf => if cf.mr = u then d.members else []
    | none => [])

/-- The graph of a resource as a client sees it in the unhinted representation, without the
optional triples of 6.3.2: stored triples, the container's membership triples, and the
membership triples of containers whose membership resource it is. -/
def effGraph (σ : Server) (r : Res) : Graph := r.graph ++ r.members ++ memberTriplesFor σ r.uri

/-- Modify one resource and give it a fresh entity tag. -/
def Server.touch (σ : Server) (u : String) (f : Res → Res) : Server :=
  { σ with res := σ.res.map (fun r => if r.uri = u then { f r with etag := σ.clock + 1 } else r),
           clock := σ.clock + 1 }

/-! ## HTTP request, response, policy -/

/-- A request, with the pieces of it the clauses talk about. -/
structure Req where
  method : Method
  uri : String
  accept : Option (List Range) := none
  contentType : Option MediaType := none
  links : List Link := []
  slug : Option String := none
  /-- `If-Match`: the entity tag the client holds (4.2.4.5). -/
  ifMatch : Option Nat := none
  prefer : Option Hints := none
  body : Body := .none
  /-- the patch document, as its semantics: a partial function on graphs (RFC 5789 and the
  patch language are delegated; 6.2.5). -/
  patch : Graph → Option Graph := fun _ => none

/-- A response, with the headers the clauses talk about. -/
structure Resp where
  status : Nat
  etag : Option Nat := none
  links : List Link := []
  allow : List Method := []
  acceptPost : Option (List MediaType) := none
  acceptPatch : Option (List MediaType) := none
  location : Option String := none
  contentType : Option MediaType := none
  /-- `Preference-Applied: return=representation` (7.2). -/
  preferenceApplied : Bool := false
  /-- the RDF entity (a graph, serialised as `contentType`); `none` for no body and HEAD. -/
  graph : Option Graph := none
  /-- LDP-NR entity. -/
  nrBody : Option String := none
  /-- the base URI used for relative-URI resolution of the request (4.2.1.5). -/
  baseUri : Option String := none
  /-- 4.2.4.3, 4.2.4.4 (SHOULD): the response body "containing information about which
  properties could not be persisted", as the list of offending triples (the format of the body
  is not constrained by LDP). -/
  problem : Graph := []

/-- The server's parameters (what the document leaves to the implementation or to other
specifications) with the properties the clauses assume. -/
structure Policy where
  /-- Optional methods (4.2.3 to 4.2.7: "this HTTP method is optional"). -/
  supportsPost : Bool
  supportsPut : Bool
  supportsDelete : Bool
  supportsPatch : Bool
  /-- Interaction models the server can create (5.2.3.4). -/
  createModels : Model → Bool
  /-- Media types accepted on POST (7.1; includes Turtle and JSON-LD, 5.2.3.5, 5.2.3.14). -/
  acceptPost : List MediaType
  /-- Additional (non-RDF) media types accepted on POST and PUT (5.2.3.3). -/
  acceptNr : List MediaType
  /-- Patch document media types (4.2.7.1). -/
  acceptPatch : List MediaType
  /-- The URI of the constraints document (4.2.1.6). -/
  constraints : String
  /-- Require `If-Match` on PUT / PATCH (4.2.4.5, 428). -/
  requireIfMatch : Bool
  /-- URI assignment: the counter, the container URI and the `Slug` hint (5.2.3.8, 5.2.3.10). -/
  mint : Nat → String → Option String → String
  /-- Resolution of a relative reference against a base (RFC 3987; 4.2.1.5, 5.2.3.7). -/
  resolve : String → Ref → String
  /-- The null relative URI resolves to the base (5.2.3.7). -/
  resolve_null : ∀ b, resolve b .null = b
  /-- Server-specific constraints on persisted content (4.2.4.3, 4.2.4.4, 5.2.3.9). -/
  acceptable : Graph → Bool
  /-- Create an associated LDP-RS for a created LDP-NR (5.2.3.12). -/
  createAssoc : Bool
  /-- Add the optional triples of 6.3.2 (descriptions of the membership resource and of the
  members) to container representations. -/
  inlineMembers : Bool
  /-- Section 2, "Minimal-container triples": "minus its membership triples (if either are
  considered part of its state)": whether the membership triples a container maintains are
  part of the container's state, i.e. in its representation when no `Prefer` hint is given
  (Example 8 shows them not to be, Example 19 shows a container whose representation has
  them; review NDW-5: the definition leaves the choice to the server). -/
  membersInContainer : Bool := true
  /-- 4.2.4.6: "LDP servers MAY choose to allow the creation of new resources using HTTP
  PUT". -/
  createByPut : Bool := false

/-- A reference policy: all methods, all models, Turtle and JSON-LD on POST, URIs from the
slug or a counter, resolution of fragments by concatenation (other references are taken as
already absolute). -/
def Policy.base : Policy where
  supportsPost := true
  supportsPut := true
  supportsDelete := true
  supportsPatch := true
  createModels := fun _ => true
  acceptPost := [turtle, jsonld]
  acceptNr := []
  acceptPatch := [⟨"text", "ldpatch"⟩]
  constraints := "http://example.org/constraints"
  requireIfMatch := false
  mint := fun n c slug => match slug with
    | some s => c ++ s
    | none => c ++ "res" ++ toString n
  resolve := fun b r => match r with
    | .null => b
    | .frag f => b ++ "#" ++ f
    | .other x => x
  resolve_null := fun _ => rfl
  acceptable := fun _ => true
  createAssoc := false
  inlineMembers := false

/-- Is the method supported on this resource? (4.2.2.1, 4.2.6.1, 4.2.8.1: GET, HEAD, OPTIONS
always; POST only on containers; the others by the server's choice.) -/
def allowed (P : Policy) (r : Res) : Method → Bool
  | .GET | .HEAD | .OPTIONS => true
  | .POST => P.supportsPost && r.model.isContainer
  | .PUT => P.supportsPut
  | .PATCH => P.supportsPatch
  | .DELETE => P.supportsDelete

/-- The `Allow` header (4.2.8.2). -/
def allowList (P : Policy) (r : Res) : List Method :=
  [Method.GET, .HEAD, .OPTIONS, .POST, .PUT, .PATCH, .DELETE].filter (allowed P r)

/-- Resolve a term of a client-sent entity against a base. -/
def resolveTerm (P : Policy) (base : String) : RTerm → Term
  | .abs t => t
  | .rel r => .iri (P.resolve base r)

/-- Resolve a client-sent triple (5.2.3.7, 4.2.1.5). -/
def resolveTriple (P : Policy) (base : String) (t : RTriple) : Triple :=
  ⟨resolveTerm P base t.s, t.p, resolveTerm P base t.o⟩

/-! ## GET: content negotiation (4.3.2) and the representation of a container (5.1.1, 7.2) -/

/-- 4.3.2.1 to 4.3.2.3: media type for a RDF source: Turtle when `Accept` is absent (4.3.2.2);
Turtle if it has the highest quality, also on ties (4.3.2.1 and its note); JSON-LD when it has
strictly higher quality (4.3.2.3); none acceptable otherwise. -/
def negotiate (acc : Option (List Range)) : Option MediaType :=
  match acc with
  | none => some turtle
  | some a =>
    if qOf a turtle > 0 ∧ qOf a turtle ≥ qOf a jsonld then some turtle
    else if qOf a jsonld > 0 then some jsonld else none

/-- The portions of a container's representation: containment triples, minimal-container
triples (the rest of its stored triples), membership triples, and the optional 6.3.2 triples
(about the membership resource; about the members). -/
structure Parts where
  containment : Graph
  minimal : Graph
  membership : Graph
  memberInfo : Graph
  contentInfo : Graph
  /-- the membership triples of other containers whose membership resource this container
  is (part of its own state as a membership resource, like `o:asset` in Example 4). -/
  ownMembership : Graph := []
  /-- whether the unhinted representation contains the membership portion
  (`Policy.membersInContainer`). -/
  unhintedMembers : Bool := true

/-- The portions of the representation of a container. -/
def parts (P : Policy) (σ : Server) (r : Res) : Parts :=
  let cf := r.cfg
  { containment := r.graph.filter (containmentShape r.uri)
    minimal := r.graph.filter (fun t => !containmentShape r.uri t)
    membership := r.members
    memberInfo := memberTriplesFor σ r.uri ++
      (if P.inlineMembers then
        (match cf with
          | some c => if c.mr ≠ r.uri then
              (match σ.get? c.mr with | some m => effGraph σ m | none => []) else []
          | none => [])
       else [])
    contentInfo := if P.inlineMembers then
        (match cf with
          | some c => (r.members.filterMap c.memberOfTriple).flatMap
              (fun m => match σ.get? m with | some x => x.graph | none => [])
          | none => [])
      else []
    ownMembership := memberTriplesFor σ r.uri
    unhintedMembers := P.membersInContainer }

/-- The triples of the chosen portions. -/
def Parts.sel (pt : Parts) (keep : Portion → Bool) : Graph :=
  (if keep .containment then pt.containment else []) ++
  (if keep .minimal then pt.minimal else []) ++
  (if keep .membership then pt.membership ++ pt.memberInfo else [])

/-- 7.2.2.1 to 7.2.2.4, 5.1.1: the representation the server returns for the hints, and
whether a hint was applied. `include` keeps the named portions; `omit` drops them; a request
with both (conflicting hints, 7.2.2.3) or with hints that name no known portion is treated as
without hints; the optional triples of 6.3.2 about the members are only added to unhinted
representations.  Without a usable hint the representation has the membership portion only
when the server counts the membership triples as part of the container's state
(`Parts.unhintedMembers`); otherwise it has the containment and minimal-container triples and
the membership triples in which the container is the membership resource. -/
def select (h : Option Hints) (pt : Parts) : Graph × Bool :=
  let full := if pt.unhintedMembers then
      pt.containment ++ pt.minimal ++ pt.membership ++ pt.memberInfo ++ pt.contentInfo
    else pt.containment ++ pt.minimal ++ pt.ownMembership
  match h with
  | none => (full, false)
  | some h =>
    if h.retRep = false then (full, false)
    else
      match h.inc, h.exc with
      | some i, none =>
        let ps := i.filterMap Portion.ofIri
        if ps.isEmpty then (full, false) else (pt.sel (fun p => decide (p ∈ ps)), true)
      | none, some o =>
        let ps := o.filterMap Portion.ofIri
        if ps.isEmpty then (full, false) else (pt.sel (fun p => decide (p ∉ ps)), true)
      | _, _ => (full, false)

/-- 4.2.2 / 4.3.2 / 5.2.2 HTTP GET and HEAD (a HEAD response has no entity). -/
def doGet (P : Policy) (σ : Server) (r : Res) (rq : Req) (head : Bool) : Resp :=
  if r.model = .nonRdfSource then
    let ok := match rq.accept with
      | none => true
      | some a => decide (qOf a r.media > 0)
    if ok then
      { status := 200, contentType := some r.media, nrBody := if head then none else some r.body }
    else { status := 406 }
  else
    match negotiate rq.accept with
    | none => { status := 406 }
    | some mt =>
      let gp : Graph × Bool :=
        if r.model.isContainer then select rq.prefer (parts P σ r)
        else (effGraph σ r, false)
      { status := 200, contentType := some mt, graph := if head then none else some gp.1,
        preferenceApplied := gp.2 }

/-! ## POST (5.2.3, 5.4.2, 5.5.2) -/

/-- The LDP classes requested by the `Link: rel="type"` headers of a create request
(5.2.3.4: "Clients use the same syntax, that is HTTP Link headers, to specify the desired
interaction model"). -/
def reqTypes (rq : Req) : List LdpClass :=
  (rq.links.filter (fun l => decide (l.rel = "type"))).filterMap (fun l => LdpClass.ofIri l.target)

/-- A validated creation. -/
structure Plan where
  uri : String
  model : Model
  graph : Graph
  body : String
  media : MediaType
  assoc : Option String

/-- A creation in container `c` has no usable member-derived URI (or `c` is a malformed
container). -/
def memberBad (c : Res) (u : String) (g : Graph) : Bool :=
  match c.cfg with
  | some cf => (memberDerived cf u g).isNone
  | none => decide (c.model ≠ .basic)

/-- Validate a POST to the container `c` and decide what is created. Failures give the status
code: 400 (request cannot be honoured: unhonourable interaction model, malformed container
representation, no usable member-derived URI, no entity), 409 (URI already used, client-supplied
containment triples, server constraint), 415 (media type). -/
def planPost (P : Policy) (σ : Server) (c : Res) (rq : Req) : Except Nat Plan :=
  let u := P.mint σ.next c.uri rq.slug
  if u ∈ σ.used ∨ (σ.get? u).isSome then .error 409
  else
    match rq.body with
    | .none => .error 400
    | .rdf g =>
      if (rq.contentType.getD turtle) ∉ P.acceptPost then .error 415
      else
        match resolveModel (reqTypes rq) true with
        | none => .error 400
        | some m =>
          let tg := g.map (resolveTriple P u)
          if !P.createModels m then .error 400
          else if tg.any (containmentShape u) then .error 409
          else if !P.acceptable tg then .error 409
          else if !containerWf m u tg then .error 400
          else if memberBad c u tg then .error 400
          else .ok ⟨u, m, tg, "", turtle, none⟩
    | .raw d =>
      match rq.contentType with
      | none => .error 415
      | some ct =>
        if ct ∉ P.acceptNr then .error 415
        else
          match resolveModel (reqTypes rq) false with
          | none => .error 400
          | some m =>
            let a := u ++ "meta"
            if !P.createModels m then .error 400
            else if memberBad c u [] then .error 400
            else if P.createAssoc ∧ (a = u ∨ a ∈ σ.used ∨ (σ.get? a).isSome) then .error 409
            else .ok ⟨u, m, [], d, ct, if P.createAssoc then some a else none⟩

/-- The member-derived URI and membership triple of a creation under the container's
configuration. -/
def Plan.memberTriple (p : Plan) (cf : Option Config) : Option Triple :=
  match cf with
  | some c => (memberDerived c p.uri p.graph).map c.triple
  | none => none

/-- The update of one resource by a creation in the container `c` (configuration `cf`,
membership triple `mt`, new URI `u`, new entity tag `ct`): the container gets the
containment triple and the membership triple; the membership resource's tag changes. -/
def commitUpd (c : Res) (cf : Option Config) (mt : Option Triple) (u : String) (ct : Nat)
    (r : Res) : Res :=
  if r.uri = c.uri then
    { r with graph := r.graph ++ [tri c.uri V.contains u], members := r.members ++ mt.toList,
             etag := ct }
  else if (cf.map (·.mr)) = some r.uri then { r with etag := ct }
  else r

/-- 5.2.3.2, 5.4.2.1, 5.5.2.1: the state after the creation: the new resource (with its
`parent` and member-derived URI), the containment triple `(c, ldp:contains, u)` in the
container, the membership triple in the container's membership triples, entity tags of the
container and the membership resource refreshed, and the URI recorded as used. -/
def commit (σ : Server) (c : Res) (p : Plan) : Server :=
  let cf := c.cfg
  let mt := p.memberTriple cf
  let ct := σ.clock + 1
  let new : Res :=
    { uri := p.uri, model := p.model, graph := p.graph, body := p.body, media := p.media,
      etag := ct, parent := some c.uri,
      memberUri := match cf with | some cc => memberDerived cc p.uri p.graph | none => none,
      describedBy := p.assoc }
  let assoc : List Res := match p.assoc with
    | some a => [{ uri := a, model := .rdfSource, etag := ct }]
    | none => []
  { res := σ.res.map (commitUpd c cf mt p.uri ct) ++ [new] ++ assoc,
    used := p.uri :: (p.assoc.toList ++ σ.used),
    next := σ.next + 2, clock := ct }

/-- 5.2.3, 5.4.2, 5.5.2 HTTP POST to an LDPC. -/
def doPost (P : Policy) (σ : Server) (c : Res) (rq : Req) : Resp × Server :=
  match planPost P σ c rq with
  | .error n => ({ status := n }, σ)
  | .ok p =>
    ({ status := 201, location := some p.uri, baseUri := some p.uri,
       links := match p.assoc with
         | some a => [⟨a, "describedby", some p.uri⟩]
         | none => [] },
     commit σ c p)

/-! ## PUT and PATCH (4.2.4, 4.2.7, 5.2.4, 5.2.7) -/

/-- The container configurations whose membership triples are managed on `r`: its own, and
those of containers whose membership resource it is. -/
def shapesFor (σ : Server) (r : Res) : List Config :=
  (match r.cfg with | some cf => [cf] | none => []) ++
  σ.res.filterMap (fun d => match d.cfg with
    | some cf => if cf.mr = r.uri then some cf else none
    | none => none)

/-- LDP-server-managed triples on `r` (Section 2): containment triples (for a container) and
membership triples. -/
def managedShape (σ : Server) (r : Res) (t : Triple) : Bool :=
  (r.model.isContainer && containmentShape r.uri t) || (shapesFor σ r).any (fun cf => cf.shape t)

/-- The LDP-server-managed triples currently in the state of `r`. -/
def managedNow (σ : Server) (r : Res) : Graph :=
  (if r.model.isContainer then r.graph.filter (containmentShape r.uri) else []) ++
  r.members ++ memberTriplesFor σ r.uri

/-- 4.2.4.5: precondition failures: 412 on mismatching `If-Match`, 428 when the server
requires `If-Match` and none is given. -/
def precond (P : Policy) (r : Res) (rq : Req) : Option Nat :=
  match rq.ifMatch with
  | some e => if e ≠ r.etag then some 412 else none
  | none => if P.requireIfMatch then some 428 else none

/-- The stored graph after a PUT of the (resolved) graph `tg` on `r`: the containment triples
the container keeps, and the triples of `tg` that are not LDP-server-managed (4.2.4.1, 5.2.4.1:
the server keeps the managed triples it maintains itself). -/
def putGraph (σ : Server) (r : Res) (tg : Graph) : Graph :=
  (if r.model.isContainer then r.graph.filter (containmentShape r.uri) else []) ++
    tg.filter (fun t => !managedShape σ r t)

/-- Replace the persistent RDF state of `r` by the (resolved) graph `tg` (4.2.4.1), failing
with 409 if the server-managed triples differ (4.2.4.3, 5.2.4.1), with 409 if the server's own
constraint rejects the content (4.2.4.4), with 400 if a container's configuration becomes
malformed, and with the precondition status otherwise (4.2.4.5: only when there is no other
error). -/
def replaceRs (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph) : Resp × Server :=
  let ng : Graph := putGraph σ r tg
  if !P.acceptable tg then ({ status := 409 }, σ)
  else if !(Graph.eqvB (tg.filter (managedShape σ r)) (managedNow σ r)) then ({ status := 409 }, σ)
  else if !containerWf r.model r.uri ng then ({ status := 400 }, σ)
  else
    match precond P r rq with
    | some n => ({ status := n }, σ)
    | none => ({ status := 204 }, σ.touch r.uri (fun x => { x with graph := ng }))

/-- 4.2.4, 5.2.4 HTTP PUT on an existing resource (creation by PUT, 4.2.4.6, is not offered). -/
def doPut (P : Policy) (σ : Server) (r : Res) (rq : Req) : Resp × Server :=
  match r.model, rq.body with
  | .nonRdfSource, .raw d =>
    match rq.contentType with
    | none => ({ status := 415 }, σ)
    | some ct =>
      if ct ∉ P.acceptNr then ({ status := 415 }, σ)
      else
        match precond P r rq with
        | some n => ({ status := n }, σ)
        | none => ({ status := 204 }, σ.touch r.uri (fun x => { x with body := d, media := ct }))
  | .nonRdfSource, _ => ({ status := 415 }, σ)
  | _, .rdf g =>
    if (rq.contentType.getD turtle) ∉ [turtle, jsonld] then ({ status := 415 }, σ)
    else replaceRs P σ r rq (g.map (resolveTriple P r.uri))
  | _, _ => ({ status := 400 }, σ)

/-- 4.2.7, 5.2.7 HTTP PATCH: the patch (a function on the graph of the resource as GET shows
it) is applied; the result must leave the server-managed triples unchanged, except that
5.2.7.1 recommends PATCH for the minimal-container triples, which are not managed. -/
def doPatch (P : Policy) (σ : Server) (r : Res) (rq : Req) : Resp × Server :=
  match rq.contentType with
  | none => ({ status := 415 }, σ)
  | some ct =>
    if ct ∉ P.acceptPatch ∨ r.model = .nonRdfSource then ({ status := 415 }, σ)
    else
      match rq.patch (effGraph σ r) with
      | none => ({ status := 422 }, σ)
      | some g => replaceRs P σ r rq g

/-- 4.2.4.3: the triples of a PUT / PATCH result `tg` on `r` that change LDP-server-managed
triples: triples of managed shape that the state does not have, and managed triples of the
state that `tg` lacks. -/
def offending (σ : Server) (r : Res) (tg : Graph) : Graph :=
  tg.filter (fun t => managedShape σ r t && !decide (t ∈ managedNow σ r)) ++
  (managedNow σ r).filter (fun t => !decide (t ∈ tg))

/-- The resolved RDF content a PUT or PATCH asks to persist on `r` (`none` for other requests
and for a PUT without RDF entity or a patch that does not apply). -/
def putEntity (P : Policy) (σ : Server) (r : Res) (rq : Req) : Option Graph :=
  match rq.method, rq.body with
  | .PUT, .rdf g => some (g.map (resolveTriple P r.uri))
  | .PATCH, _ => rq.patch (effGraph σ r)
  | _, _ => none

/-- 4.2.4.3 and 4.2.4.4 (SHOULD): the body of a 409 answer to a PUT or PATCH: the whole
content when the server's own constraint (`Policy.acceptable`, a parameter on whole graphs)
rejects it, and the offending server-managed triples. -/
def problemOf (P : Policy) (σ : Server) (r : Res) (rq : Req) (rs : Resp) : Graph :=
  if rs.status = 409 then
    match putEntity P σ r rq with
    | some tg => (if P.acceptable tg then [] else tg) ++ offending σ r tg
    | none => []
  else []

/-! ## Creation by PUT (4.2.4.6, 5.2.4.2) -/

/-- 4.2.4.6 (MAY), 5.2.4.2, 6.1.2: validate a PUT to a URI the server does not host, when the
policy allows creation by PUT.  The URI is the request URI; it is refused (409) if it was ever
assigned before (5.2.4.2: "SHOULD NOT re-use URIs"); the interaction model is chosen as on
POST (5.2.3.4); the content is checked like a POST entity (client-supplied containment
triples, the server's constraint, the container representation clauses).  The created
resource has no container (containment is only created by POST to an LDPC). -/
def planPut (P : Policy) (σ : Server) (rq : Req) : Except Nat Plan :=
  let u := rq.uri
  if u ∈ σ.used then .error 409
  else
    match rq.body with
    | .none => .error 400
    | .rdf g =>
      if (rq.contentType.getD turtle) ∉ [turtle, jsonld] then .error 415
      else
        match resolveModel (reqTypes rq) true with
        | none => .error 400
        | some m =>
          let tg := g.map (resolveTriple P u)
          if !P.createModels m then .error 400
          else if tg.any (containmentShape u) then .error 409
          else if !P.acceptable tg then .error 409
          else if !containerWf m u tg then .error 400
          else .ok ⟨u, m, tg, "", turtle, none⟩
    | .raw d =>
      match rq.contentType with
      | none => .error 415
      | some ct =>
        if ct ∉ P.acceptNr then .error 415
        else
          match resolveModel (reqTypes rq) false with
          | none => .error 400
          | some m => if !P.createModels m then .error 400 else .ok ⟨u, m, [], d, ct, none⟩

/-- The resource a creation plan describes, with entity tag `ct` and no container. -/
def Plan.toRes (p : Plan) (ct : Nat) : Res :=
  { uri := p.uri, model := p.model, graph := p.graph, body := p.body, media := p.media,
    etag := ct }

/-- 4.2.4.6: creation by PUT: 201 with `Location`, the type links of the new resource, its
entity tag, and the base URI of the created resource (4.2.1.5); the URI is recorded as used. -/
def putCreate (P : Policy) (σ : Server) (rq : Req) : Resp × Server :=
  match planPut P σ rq with
  | .error n => ({ status := n }, σ)
  | .ok p =>
    let ct := σ.clock + 1
    ({ status := 201, location := some p.uri, baseUri := some p.uri, etag := some ct,
       links := p.model.typeLinks.map (fun t => (⟨t, "type", none⟩ : Link)) },
     { σ with res := σ.res ++ [p.toRes ct], used := p.uri :: σ.used, clock := ct })

/-! ## DELETE (4.2.5, 5.2.5, 5.4.3) -/

/-- Closure under containment: the URIs of resources whose `parent` is in the set, `fuel`
rounds (a resource is created before its children, so the depth is at most the number of
resources). -/
def descendants (rs : List Res) (gone : List String) : Nat → List String
  | 0 => gone
  | n + 1 =>
    descendants rs (gone ++ (rs.filter (fun x => match x.parent with
      | some p => decide (p ∈ gone ∧ x.uri ∉ gone)
      | none => false)).map (·.uri)) n

/-- The URIs removed with `r`: `r` itself, the resources contained in it (recursively), and the
associated LDP-RSs created for any of them. -/
def goneSet (σ : Server) (r : Res) : List String :=
  let gone := descendants σ.res [r.uri] σ.res.length
  gone ++ (σ.res.filter (fun x => decide (x.uri ∈ gone))).filterMap (·.describedBy)

/-- The update of the container `pc` that created the deleted resource `r`. -/
def deleteUpd (r : Res) (pc : String) (ct : Nat) (x : Res) : Res :=
  if x.uri = pc then
    { x with graph := x.graph.filter (fun t => decide (t ≠ tri pc V.contains r.uri)),
             members := (match x.cfg, r.memberUri with
               | some cf, some m => x.members.filter (fun t => decide (t ≠ cf.triple m))
               | _, _ => x.members),
             etag := ct }
  else x

/-- The state after deleting `r`: the resource, the resources contained in it (the table of
5.1: "contained LDPRs may be removed"), the associated LDP-RSs the server created (5.2.5.2) are
removed; in the container that created `r` the containment triple (5.2.5.1) and the membership
triple of `r`'s member-derived URI (5.4.3.1) are removed. -/
def deleteState (σ : Server) (r : Res) : Server :=
  let res1 := σ.res.filter (fun x => decide (x.uri ∉ goneSet σ r))
  let ct := σ.clock + 1
  let res2 :=
    match r.parent with
    | none => res1
    | some pc => res1.map (deleteUpd r pc ct)
  { σ with res := res2, clock := ct }

/-- 4.2.5, 5.2.5, 5.4.3 HTTP DELETE. -/
def doDelete (_P : Policy) (σ : Server) (r : Res) : Resp × Server :=
  ({ status := 204 }, deleteState σ r)

/-! ## The server -/

/-- The headers every response to an LDPR carries, added to the outcome of a method:
`Link` types (4.2.1.4, 5.2.1.4, 4.4.1.2), the `describedby` link of an LDP-NR with an
associated LDP-RS (5.2.8.1), `constrainedBy` on 4xx responses to POST, PUT and
PATCH (4.2.1.6), `Allow`, `Accept-Post`, `Accept-Patch` (4.2.8.2, 4.2.7.1, 5.2.3.13, 7.1.2),
the entity tag of representations and of successful HEAD / PUT / PATCH responses (4.2.1.3), the
base URI (4.2.1.5). -/
def decorate (P : Policy) (σ' : Server) (r : Res) (rq : Req) (rs : Resp) : Resp :=
  let failed := (rq.method = .POST ∨ rq.method = .PUT ∨ rq.method = .PATCH) ∧
    400 ≤ rs.status ∧ rs.status < 500
  { rs with
    links := r.model.typeLinks.map (fun t => (⟨t, "type", none⟩ : Link)) ++ rs.links ++
      (match r.describedBy with
        | some a => [(⟨a, "describedby", some r.uri⟩ : Link)]
        | none => []) ++
      (if failed then [⟨P.constraints, V.constrainedBy, some rq.uri⟩] else [])
    allow := allowList P r
    acceptPost := if allowed P r .POST then some (P.acceptPost ++ P.acceptNr) else none
    acceptPatch := if allowed P r .PATCH then some P.acceptPatch else none
    etag := if rs.graph.isSome ∨ rs.nrBody.isSome ∨
        (200 ≤ rs.status ∧ rs.status < 300 ∧
          (rq.method = .HEAD ∨ rq.method = .PUT ∨ rq.method = .PATCH))
      then (σ'.get? r.uri).map (·.etag) else none
    baseUri := match rs.baseUri with | some b => some b | none => some rq.uri
    problem := problemOf P σ' r rq rs }

/-- The outcome of a method on an existing resource, before decoration. -/
def dispatch (P : Policy) (σ : Server) (r : Res) (rq : Req) : Resp × Server :=
  if !allowed P r rq.method then ({ status := 405 }, σ)
  else
    match rq.method with
    | .GET => (doGet P σ r rq false, σ)
    | .HEAD => (doGet P σ r rq true, σ)
    | .OPTIONS => ({ status := 200 }, σ)
    | .POST => doPost P σ r rq
    | .PUT => doPut P σ r rq
    | .PATCH => doPatch P σ r rq
    | .DELETE => doDelete P σ r

/-- Serve a request: requests to resources the server does not host get 404 and no LDP
headers (Section 3: "LDP does not constrain its behavior when serving other HTTP resources"),
except a PUT when the policy allows creation by PUT (4.2.4.6); requests to an LDPR get the
outcome of the method with the headers above. -/
def serve (P : Policy) (σ : Server) (rq : Req) : Resp × Server :=
  match σ.get? rq.uri with
  | none =>
    if rq.method = .PUT ∧ P.supportsPut = true ∧ P.createByPut = true then putCreate P σ rq
    else ({ status := 404 }, σ)
  | some r =>
    let o := dispatch P σ r rq
    (decorate P o.2 r rq o.1, o.2)

end Owl2Verify.SemWeb.Full.Ldp
