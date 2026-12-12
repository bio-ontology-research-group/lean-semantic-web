import Owl2Verify.SemWeb.Full.Ldp.Examples
/-!
  Owl2Verify.SemWeb.Full.Ldp.Examples2

  Checks for clauses the document gives no example for: content negotiation (4.3.2),
  PUT with and without `If-Match`, round trips (4.3.1.11), refusal of changes to
  LDP-server-managed triples (4.2.4.3, 5.2.4.1), PATCH (5.2.7.1), creation of non-RDF sources
  with an associated RDF source (5.2.3.3, 5.2.3.12, 5.2.5.2, 5.2.8.1), interaction models
  requested at creation (5.2.3.4), URI re-use (5.2.3.11), the `Allow`, `Accept-Post`,
  `Accept-Patch` headers on OPTIONS (4.2.7.1, 4.2.8.2, 5.2.3.13), type multiplicity
  (4.3.1.7, 4.3.1.8), non-exclusive membership (6.1.1).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 20000

namespace Owl2Verify.SemWeb.Full.Ldp.Examples

open Owl2Verify.SemWeb.Full.Ldp

/-! ## Content negotiation (4.3.2.1 to 4.3.2.3) -/

def accTtl : Range := ⟨"text", "turtle", 1000⟩
def accLd : Range := ⟨"application", "ld+json", 1000⟩

theorem negotiation_cases :
    negotiate none = some turtle ∧
    negotiate (some [accTtl]) = some turtle ∧
    negotiate (some [accLd]) = some jsonld ∧
    negotiate (some [accTtl, accLd]) = some turtle ∧
    negotiate (some [⟨"application", "ld+json", 1000⟩, ⟨"text", "turtle", 500⟩]) = some jsonld ∧
    negotiate (some [⟨"application", "ld+json", 500⟩, ⟨"text", "turtle", 1000⟩]) = some turtle ∧
    negotiate (some [⟨"*", "*", 1000⟩]) = some turtle ∧
    negotiate (some [⟨"application", "json", 1000⟩]) = none ∧
    negotiate (some [⟨"text", "turtle", 0⟩, accLd]) = some jsonld ∧
    negotiate (some [⟨"text", "*", 1000⟩, ⟨"text", "turtle", 200⟩, accLd]) = some jsonld := by
  decide +kernel

/-! ## PUT, `If-Match`, round trip -/

def put (u : String) (g : List RTriple) : Req :=
  { method := .PUT, uri := u, contentType := some turtle, body := .rdf g }

/-- The entity of a PUT that sends back exactly the triples of a GET. -/
def asBody (g : Graph) : List RTriple := g.map (fun t => ⟨.abs t.s, t.p, .abs t.o⟩)

/-- 4.3.1.11: a client that sends back the triples it got is accepted; the container keeps its
containment triples and the state (as seen by GET) is unchanged. -/
theorem put_roundtrip :
    let o := serve Pall srv1 (put c1 (asBody (repr' Pall srv1 c1)))
    o.1.status = 204 ∧ Graph.eqvB (repr' Pall o.2 c1) (repr' Pall srv1 c1) = true := by
  decide +kernel

/-- 4.2.4.1 and 4.2.4.3: a PUT that adds a client-chosen title and keeps the managed triples
replaces the non-managed state. -/
theorem put_replaces :
    let g := ex1Graph.filter (fun t => t.p ≠ dctTitle) ++ [trl c1 dctTitle "New title"]
    let o := serve Pall srv1 (put c1 (asBody g))
    o.1.status = 204 ∧ Graph.eqvB (repr' Pall o.2 c1) g = true := by
  decide +kernel

/-- 5.2.4.1, 4.2.4.3: a PUT that removes a containment triple, or adds one, fails with 409 and
leaves the state unchanged. -/
theorem put_containment_refused :
    let drop := ex1Graph.filter (fun t => t ≠ tri c1 V.contains (c1 ++ "r3"))
    let add := ex1Graph ++ [tri c1 V.contains (c1 ++ "r9")]
    (serve Pall srv1 (put c1 (asBody drop))).1.status = 409 ∧
    (serve Pall srv1 (put c1 (asBody drop))).2 = srv1 ∧
    (serve Pall srv1 (put c1 (asBody add))).1.status = 409 ∧
    (serve Pall srv1 (put c1 (asBody add))).2 = srv1 := by
  decide +kernel

/-- 4.2.4.5: `If-Match` with a stale tag gives 412 (only when nothing else is wrong); with the
current tag the PUT succeeds and the tag changes; a server that requires `If-Match` answers 428
when it is missing; an earlier error (409) takes precedence over the precondition status. -/
theorem put_ifmatch :
    let g := asBody (repr' Pall srv1 c1)
    let Preq : Policy := { Pall with requireIfMatch := true }
    (serve Pall srv1 { put c1 g with ifMatch := some 99 }).1.status = 412 ∧
    (serve Pall srv1 { put c1 g with ifMatch := some 99 }).2 = srv1 ∧
    (serve Pall srv1 { put c1 g with ifMatch := some 1 }).1.status = 204 ∧
    ((serve Pall srv1 { put c1 g with ifMatch := some 1 }).1.etag ≠ some 1) ∧
    (serve Preq srv1 (put c1 g)).1.status = 428 ∧
    (serve Preq srv1 (put c1 g)).2 = srv1 ∧
    (serve Preq srv1 { put c1 (asBody (ex1Graph.filter (fun t => t ≠ tri c1 V.contains (c1 ++ "r3")))) with
        ifMatch := some 99 }).1.status = 409 := by
  decide +kernel

/-- 4.2.4.4: content the server chooses not to persist is refused with 4xx. -/
theorem put_unacceptable :
    let Pno : Policy := { Pall with acceptable := fun g => !g.any (fun t => t.p == "http://example.org/forbidden") }
    let g := asBody (repr' Pno srv1 c1) ++ [⟨.abs (.iri c1), "http://example.org/forbidden", .abs (.lit "x")⟩]
    (serve Pno srv1 (put c1 g)).1.status = 409 ∧ (serve Pno srv1 (put c1 g)).2 = srv1 := by
  decide +kernel

/-- 4.2.4.6 (MAY): this server does not create by PUT; a PUT to an unknown URI answers 404. -/
theorem put_no_create :
    (serve Pall srv1 (put "http://example.org/c1/new" [])).1.status = 404 ∧
    (serve Pall srv1 (put "http://example.org/c1/new" [])).2 = srv1 := by
  decide +kernel

/-! ## PATCH (4.2.7.1, 5.2.7.1) -/

def ldpatch : MediaType := ⟨"text", "ldpatch"⟩

def patchReq (u : String) (f : Graph → Option Graph) : Req :=
  { method := .PATCH, uri := u, contentType := some ldpatch, patch := f }

/-- 5.2.7.1: PATCH updates the minimal-container triples (here: the title) without touching
containment; a patch that changes a containment triple is refused (409); a patch the server
cannot apply gives 422; an unsupported patch media type gives 415. -/
theorem patch_cases :
    let upd := fun (g : Graph) => some (g.filter (fun t => t.p ≠ dctTitle) ++ [trl c1 dctTitle "Patched"])
    let bad := fun (g : Graph) => some (g ++ [tri c1 V.contains (c1 ++ "r9")])
    let o := serve Pall srv1 (patchReq c1 upd)
    o.1.status = 204 ∧ trl c1 dctTitle "Patched" ∈ repr' Pall o.2 c1 ∧
    trl c1 dctTitle "A very simple container" ∉ repr' Pall o.2 c1 ∧
    (∀ r, r ∈ ["r1", "r2", "r3"] → tri c1 V.contains (c1 ++ r) ∈ repr' Pall o.2 c1) ∧
    (serve Pall srv1 (patchReq c1 bad)).1.status = 409 ∧
    (serve Pall srv1 (patchReq c1 (fun _ => none))).1.status = 422 ∧
    (serve Pall srv1 { patchReq c1 upd with contentType := some turtle }).1.status = 415 := by
  decide +kernel

/-- 4.2.7.1, 4.2.8.2, 5.2.3.13: OPTIONS lists the methods, `Accept-Post` iff POST is allowed,
`Accept-Patch` iff PATCH is. -/
theorem options_headers :
    let o := serve Pall srv1 { method := .OPTIONS, uri := c1 }
    o.1.status = 200 ∧ o.1.allow = [.GET, .HEAD, .OPTIONS, .POST, .PUT, .PATCH, .DELETE] ∧
    o.1.acceptPost = some [turtle, jsonld] ∧ o.1.acceptPatch = some [ldpatch] ∧
    (serve Pall srv1 { method := .OPTIONS, uri := c1 ++ "r1" }).1.acceptPost = none ∧
    (serve Pall srv1 { method := .OPTIONS, uri := c1 ++ "r1" }).1.allow =
      [.GET, .HEAD, .OPTIONS, .PUT, .PATCH, .DELETE] ∧
    (serve Pex srv1 { method := .OPTIONS, uri := c1 }).1.acceptPatch = none ∧
    (serve Pex srv1 { method := .PATCH, uri := c1, contentType := some ldpatch }).1.status = 405 := by
  decide +kernel

/-- 4.2.1.6: a refused creation carries the `constrainedBy` link (context: the effective
request URI) and is also reported for PUT and PATCH; successful responses do not carry it. -/
theorem constrained_by :
    let Pnop : Policy := { Pall with supportsPost := false }
    let o := serve Pnop srv1 (postTo c1 newRs)
    o.1.status = 405 ∧
    o.1.links.any (fun l => l.rel == V.constrainedBy && l.context == some c1 &&
      l.target == "http://example.org/constraints") = true ∧
    (serve Pall srv1 (getTtl c1)).1.links.any (fun l => l.rel == V.constrainedBy) = false := by
  decide +kernel

/-! ## Non-RDF sources (5.2.3.3, 5.2.3.12, 5.2.5.2, 5.2.8.1) -/

def png : MediaType := ⟨"image", "png"⟩
def Pnr : Policy := { Pall with acceptNr := [png], createAssoc := true }

def srvC : Server :=
  { res := [{ uri := c1, model := .basic, graph := [tyT c1 V.BasicContainer], etag := 1 }],
    used := [c1], next := 1, clock := 1 }

def postPng : Req :=
  { method := .POST, uri := c1, contentType := some png, body := .raw "PNG", slug := some "pic" }

/-- 5.2.3.12: the creation response has `Link: <c1/picmeta>; rel="describedby"; anchor=<c1/pic>`. -/
theorem nr_post :
    let o := serve Pnr srvC postPng
    o.1.status = 201 ∧ o.1.location = some (c1 ++ "pic") ∧
    (⟨c1 ++ "picmeta", "describedby", some (c1 ++ "pic")⟩ : Link) ∈ o.1.links ∧
    (o.2.get? (c1 ++ "pic")).map (·.model) = some .nonRdfSource ∧
    (o.2.get? (c1 ++ "picmeta")).map (·.model) = some .rdfSource ∧
    tri c1 V.contains (c1 ++ "pic") ∈ repr' Pnr o.2 c1 := by
  decide +kernel

/-- 5.2.8.1 and 4.4.1.2: later requests to the LDP-NR carry the same `describedby` link and the
`NonRDFSource` type link; GET returns the content. -/
theorem nr_get_options :
    let o := (serve Pnr srvC postPng).2
    let g := serve Pnr o (getTtl (c1 ++ "pic"))
    g.1.status = 406 ∧
    let g2 := serve Pnr o { method := .GET, uri := c1 ++ "pic" }
    g2.1.status = 200 ∧ g2.1.nrBody = some "PNG" ∧ g2.1.contentType = some png ∧
    (⟨c1 ++ "picmeta", "describedby", some (c1 ++ "pic")⟩ : Link) ∈ g2.1.links ∧
    g2.1.links.any (fun l => l.target == V.NonRDFSource && l.rel == "type") = true ∧
    (⟨c1 ++ "picmeta", "describedby", some (c1 ++ "pic")⟩ : Link) ∈
      (serve Pnr o { method := .OPTIONS, uri := c1 ++ "pic" }).1.links ∧
    (serve Pnr o { method := .HEAD, uri := c1 ++ "pic" }).1.etag.isSome = true := by
  decide +kernel

/-- 5.2.5.2 and 5.2.5.1: deleting the LDP-NR deletes the associated LDP-RS the server created
and the containment triple. -/
theorem nr_delete :
    let o := (serve Pnr srvC postPng).2
    let d := serve Pnr o { method := .DELETE, uri := c1 ++ "pic" }
    d.1.status = 204 ∧ d.2.get? (c1 ++ "picmeta") = none ∧ d.2.get? (c1 ++ "pic") = none ∧
    tri c1 V.contains (c1 ++ "pic") ∉ repr' Pnr d.2 c1 := by
  decide +kernel

/-- 5.2.3.3 (MAY): a server that accepts no non-RDF media type answers 415. -/
theorem nr_unsupported :
    (serve Pall srvC postPng).1.status = 415 ∧ (serve Pall srvC postPng).2 = srvC := by
  decide +kernel

/-! ## Interaction models requested at creation (5.2.3.4) -/

def lnk (c : LdpClass) : Link := ⟨c.iri, "type", none⟩

def bcBody : List RTriple := [⟨.rel .null, V.rdfType, .abs (.iri V.BasicContainer)⟩]

/-- LDPCs can be used to create LDPCs (note of 5.2.3.4): a Basic Container is created by a POST
that requests it; the new resource is itself a container (POST to it succeeds, its `Link`
advertises `ldp:BasicContainer`). -/
theorem create_container :
    let o := serve Pall srv1 { postTo c1 bcBody with links := [lnk .basic], slug := some "sub" }
    let u := c1 ++ "sub/"
    o.1.status = 201 ∧ o.1.location = some (c1 ++ "sub") ∧
    (o.2.get? (c1 ++ "sub")).map (·.model) = some .basic ∧
    (serve Pall o.2 (postTo (c1 ++ "sub") newRs)).1.status = 201 ∧
    (serve Pall o.2 (getTtl (c1 ++ "sub"))).1.links.any
      (fun l => l.target == V.BasicContainer) = true := by
  decide +kernel

/-- 5.2.3.4: the server's statement wins: a body that claims `ldp:BasicContainer` but a request
for the `ldp:RDFSource` interaction model gives a plain RDF source (POST to it is refused). -/
theorem server_statement_wins :
    let o := serve Pall srv1 { postTo c1 bcBody with links := [lnk .rdfSource], slug := some "plain" }
    o.1.status = 201 ∧ (o.2.get? (c1 ++ "plain")).map (·.model) = some .rdfSource ∧
    (serve Pall o.2 (postTo (c1 ++ "plain") newRs)).1.status = 405 ∧
    (serve Pall o.2 (getTtl (c1 ++ "plain"))).1.links.any
      (fun l => l.target == V.BasicContainer) = false := by
  decide +kernel

/-- 5.2.3.4: requested models that cannot all be honoured fail the request (400): a Basic
Container together with a Non-RDF Source; a Direct Container whose body has no
`ldp:membershipResource`; a model the server cannot create. -/
theorem unhonourable_models :
    let both := { postTo c1 bcBody with links := [lnk .basic, lnk .nonRdfSource] }
    let noCfg := { postTo c1 bcBody with links := [lnk .direct] }
    let Pnobc : Policy := { Pall with createModels := fun m => m != .basic }
    (serve Pall srv1 both).1.status = 400 ∧ (serve Pall srv1 both).2 = srv1 ∧
    (serve Pall srv1 noCfg).1.status = 400 ∧
    (serve Pnobc srv1 { postTo c1 bcBody with links := [lnk .basic] }).1.status = 400 := by
  decide +kernel

/-- 5.2.3.4: a Direct Container can be created with its configuration triples and then
behaves as one (membership triples are created in its membership resource). -/
theorem create_direct_container :
    let body : List RTriple :=
      [⟨.rel .null, V.rdfType, .abs (.iri V.DirectContainer)⟩,
       ⟨.rel .null, V.membershipResource, .rel .null⟩,
       ⟨.rel .null, V.hasMemberRelation, .abs (.iri V.member)⟩]
    let o := serve Pall srv1 { postTo c1 body with links := [lnk .direct], slug := some "dc" }
    let d := c1 ++ "dc"
    o.1.status = 201 ∧
    (let o2 := serve Pall o.2 { postTo d newRs with slug := some "m1" }
     o2.1.status = 201 ∧ tri d V.member (d ++ "m1") ∈ repr' Pall o2.2 d) := by
  decide +kernel

/-! ## URI re-use (5.2.3.11) and the slug (5.2.3.10) -/

/-- A POST with a slug already used (also by a deleted resource) is refused: URIs are not
re-used. -/
theorem no_reuse :
    let r := { postTo c1 newRs with slug := some "x" }
    let o1 := serve Pall srv1 r
    let o2 := serve Pall o1.2 r
    let d := serve Pall o2.2 { method := .DELETE, uri := c1 ++ "x" }
    let o3 := serve Pall d.2 r
    o1.1.location = some (c1 ++ "x") ∧ o2.1.status = 409 ∧ d.1.status = 204 ∧
    o3.1.status = 409 ∧ (c1 ++ "x") ∈ o3.2.used := by
  decide +kernel

/-! ## Types (4.3.1.7, 4.3.1.8, 4.3.1.9, 6.3.3), non-exclusive membership (6.1.1) -/

/-- 4.3.1.7 and 6.3.3: an LDP-RS can have several `rdf:type` triples. -/
theorem multiple_types :
    let o := serve Pall srv1 { put (c1 ++ "r1") [⟨.rel .null, V.rdfType, .abs (.iri oStock)⟩,
                                                  ⟨.rel .null, V.rdfType, .abs (.iri oCash)⟩] with
                                  ifMatch := none }
    o.1.status = 204 ∧ tyT (c1 ++ "r1") oStock ∈ repr' Pall o.2 (c1 ++ "r1") ∧
    tyT (c1 ++ "r1") oCash ∈ repr' Pall o.2 (c1 ++ "r1") := by
  decide +kernel

/-- 4.3.1.8: the types of an LDP-RS can change over time. -/
theorem types_change :
    let o1 := serve Pall srv1 (put (c1 ++ "r1") [⟨.rel .null, V.rdfType, .abs (.iri oStock)⟩])
    let o2 := serve Pall o1.2 (put (c1 ++ "r1") [⟨.rel .null, V.rdfType, .abs (.iri oCash)⟩])
    tyT (c1 ++ "r1") oStock ∈ repr' Pall o1.2 (c1 ++ "r1") ∧
    tyT (c1 ++ "r1") oStock ∉ repr' Pall o2.2 (c1 ++ "r1") ∧
    tyT (c1 ++ "r1") oCash ∈ repr' Pall o2.2 (c1 ++ "r1") := by
  decide +kernel

/-- 6.1.1: LDPC membership is not exclusive: the same resource is a member of two containers.
(The two containers of Example 6 share the membership resource; a third container can list
the same member.) -/
theorem membership_not_exclusive :
    let both := (serve Pall srvNW
      { postTo advs [⟨.rel .null, V.rdfType, .abs (.iri oAdvisorC)⟩,
                     ⟨.rel .null, foafPrimaryTopic, .abs (.iri bobMe)⟩] with slug := some "bob2" })
    tri nw oAdvisor bobMe ∈ repr' Pall both.2 nw ∧
    (both.2.get? (advs ++ "bob")).map (·.memberUri) = some (some bobMe) ∧
    (both.2.get? (advs ++ "bob2")).map (·.memberUri) = some (some bobMe) := by
  decide +kernel

/-! ## Checks behind the observations of the coverage file -/

/-- Example 8 under a policy that counts membership triples as part of the container's state
(`membersInContainer`, the default): the unhinted representation of the assets container then
contains the membership triples (the net worth resource's `o:asset` triples), as the
hypothetical container of Example 19 does; Example 8 does not.  Not a contradiction of the
document (review NDW-5: Section 2 leaves the choice open); `ex8_literal` reproduces Example 8
under the other choice. -/
theorem ex8_unhinted_differs :
    tri nw oAsset (assets ++ "a1") ∈ repr' PexC srvNW assets ∧
    tri nw oAsset (assets ++ "a1") ∉ assetsDoc := by
  decide +kernel

/-- 5.5.1.2: "LDP does not define the behavior when more than one triple containing the
predicate P is present": this model refuses such a creation (400). -/
theorem icr_several_refused :
    let rq := { postTo advs [⟨.rel .null, foafPrimaryTopic, .rel (.frag "a")⟩,
                            ⟨.rel .null, foafPrimaryTopic, .rel (.frag "b")⟩] with
                slug := some "two" }
    (serve Pall srvNW rq).1.status = 400 ∧ (serve Pall srvNW rq).2 = srvNW := by
  decide +kernel

/-- 5.4.2.1 after a change of configuration: a PATCH that changes the liabilities container's
`ldp:hasMemberRelation` from `o:liability` to `o:asset` is accepted, and the membership triples
made earlier keep the old predicate, so they are no longer "consistent with any LDP-defined
predicates it exposes"; the document says nothing about this case. -/
theorem config_change_stale :
    let upd := fun (g : Graph) =>
      some (g.filter (fun t => t ≠ tri liabs V.hasMemberRelation oLiability) ++
        [tri liabs V.hasMemberRelation oAsset])
    let o := serve Pall srvNW (patchReq liabs upd)
    o.1.status = 204 ∧ tri nw oLiability (liabs ++ "l1") ∈ repr' Pall o.2 nw ∧
    ((o.2.get? liabs).bind (·.cfg)).map (·.rel) = some oAsset := by
  decide +kernel

/-- 5.2.3.4: with no `Link: rel="type"` header the document leaves the interaction model open;
this model creates an RDF source from an RDF entity and an LDP-NR from a non-RDF entity. -/
theorem default_models :
    ((serve Pall srv1 { postTo c1 bcBody with slug := some "d" }).2.get? (c1 ++ "d")).map (·.model)
      = some .rdfSource ∧
    ((serve Pnr srvC postPng).2.get? (c1 ++ "pic")).map (·.model) = some .nonRdfSource := by
  decide +kernel

/-- Example 16 against 5.2.1.4: the response to the POST to the advisors Indirect Container
shows `Link: <ldp#RDFSource>; rel="type"`, but 5.2.1.4 requires the container type on "all
responses to requests made to the LDPC's HTTP Request-URI"; this model sends
`ldp:IndirectContainer` (and Example 12, the analogous POST to a Direct Container, shows
`ldp:DirectContainer`). -/
theorem ex16_links_differ :
    (serve Pall srvNW ex15Req).1.links.map (·.target) = [V.Resource, V.IndirectContainer] ∧
    (serve Pall srvNW ex11Req).1.links.map (·.target) = [V.Resource, V.DirectContainer] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Ldp.Examples
