import Owl2Verify.SemWeb.Full.Lws.Examples
/-!
  Owl2Verify.SemWeb.Full.Lws.Examples2

  Linked Web Storage Protocol 1.0 (W3C Working Draft 03 December 2026): the examples of 8.4 to
  8.6, the storage description served at the storage URI, the 7.1.4 representation and its RDF
  tabs, and Section 9 notifications, on the reference server and fixtures of `Lws.Examples`.
-/

namespace Owl2Verify.SemWeb.Full.Lws

/-! ## 8.4 Update -/

/-- "Example (PUT to update a resource)" with a matching If-Match: 204. -/
def qPut : Req :=
  { method := .PUT, target := "/alice/personalinfo.json", agent := some alice,
    contentType := some "application/json", ifMatch := some 7,
    body := .text "{\"name\":\"Alice\",\"age\":30,\"city\":\"New London\",\"state\":\"Connecticut\"}" }

theorem put_example :
    (serve toyPol s1 qPut).1.status = 204 ∧ serveOk toyPol anyCid s1 qPut = true := by decide +kernel

/-- "If the If-Match precondition did not match ... the server responds with 412". -/
theorem put_precondition_failed :
    (serve toyPol s1 { qPut with ifMatch := some 6 }).1.status = 412 ∧
    serveOk toyPol anyCid s1 { qPut with ifMatch := some 6 } = true := by decide +kernel

/-- PUT for a resource that does not exist: 404; anonymous: 401 with `WWW-Authenticate`; bob:
403. -/
theorem put_errors :
    (serve toyPol s1 { qPut with target := "/alice/nothing.json" }).1.status = 404 ∧
    (serve toyPol s1 { qPut with agent := none }).1.status = 401 ∧
    (serve toyPol s1 { qPut with agent := none }).1.wwwAuthenticate = true ∧
    (serve toyPol s1 { qPut with agent := some bob }).1.status = 403 := by decide +kernel

/-- "Example (PUT to replace a linkset)": the client reads the linkset and PUTs a complete one
with a license link added; 204, and the license is now user metadata. -/
def qPutLinkset : Req :=
  { method := .PUT, target := "/alice/personalinfo.json.meta", agent := some alice,
    contentType := some linksetMedia,
    body := .json (.obj [("linkset", .arr [.obj [("anchor", .str "/alice/personalinfo.json"),
      ("up", .arr [.obj [("href", .str "/alice/")]]),
      ("describedby", .arr [.obj [("href", .str "/schemas/personal-info.json")]]),
      ("license", .arr [.obj [("href", .str "https://creativecommons.org/licenses/by/4.0/")]])]])]) }

theorem put_linkset_example :
    let (p, s') := serve toyPol s1 qPutLinkset
    p.status == 204 &&
    (s'.find? "/alice/personalinfo.json").any (fun r =>
      hasLink r.userLinks "license" "https://creativecommons.org/licenses/by/4.0/") &&
    serveOk toyPol anyCid s1 qPutLinkset = true := by decide +kernel

/-- GET of a linkset: `application/linkset+json`, ETag, `Allow` with GET and PATCH (and PUT),
`Accept-Patch: application/json-patch+json` (8.1.1). -/
theorem get_linkset :
    let q : Req := { method := .GET, target := "/alice/notes/shoppinglist.txt.meta", agent := some alice }
    let (p, _) := serve toyPol s1 q
    p.status == 200 && p.contentType.any (fun m => strEq m.type linksetMedia) &&
    p.allow.contains .PATCH && p.allow.contains .PUT && strIn jsonPatchMedia p.acceptPatch &&
    serveOk toyPol anyCid s1 q = true := by decide +kernel

/-- A server without linkset PUT answers 405 (8.1.1). -/
theorem put_linkset_unsupported :
    (serve { toyPol with linksetPut := false } s1 qPutLinkset).1.status = 405 := by decide +kernel

/-! ## 8.5 Delete -/

/-- "Example (DELETE a non-container resource)" with a matching If-Match: 204, and the resource is
gone from the container. -/
def qDelete : Req :=
  { method := .DELETE, target := "/alice/notes/shoppinglist.txt", agent := some alice, ifMatch := some 5 }

theorem delete_example :
    let (p, s') := serve toyPol s1 qDelete
    p.status == 204 && !s'.has "/alice/notes/shoppinglist.txt" &&
    !strIn "/alice/notes/shoppinglist.txt" (s'.itemsOf "/alice/notes/") &&
    serveOk toyPol anyCid s1 qDelete = true := by decide +kernel

/-- "Example (DELETE a non-empty container without recursion)": 409 Conflict. -/
theorem delete_nonempty :
    let q : Req := { method := .DELETE, target := "/alice/notes/", agent := some alice }
    (serve toyPol s1 q).1.status == 409 && serveOk toyPol anyCid s1 q = true := by decide +kernel

/-- "Example (DELETE a container with recursion, if supported)": `Depth: infinity`, 204, and the
container and its members are gone. -/
theorem delete_recursive :
    let q : Req := { method := .DELETE, target := "/alice/notes/", agent := some alice,
                     depth := some "infinity" }
    let (p, s') := serve toyPol s1 q
    p.status == 204 && !s'.has "/alice/notes/" && !s'.has "/alice/notes/todo.json" &&
    serveOk toyPol anyCid s1 q = true := by decide +kernel

/-- 8.5 authorization: anonymous 401, bob 403. -/
theorem delete_unauthorized :
    (serve toyPol s1 { qDelete with agent := none }).1.status = 401 ∧
    (serve toyPol s1 { qDelete with agent := some bob }).1.status = 403 ∧
    serveOk toyPol anyCid s1 { qDelete with agent := some bob } = true := by decide +kernel

/-! ## 8.6 Moving resources -/

/-- A move by JSON Patch on the linkset: replace the target of the up link (8.6 examples). -/
def qMove (r dest : String) : Req :=
  { method := .PATCH, target := r ++ ".meta", agent := some alice, contentType := some jsonPatchMedia,
    body := .json (.arr [.obj [("op", .str "replace"), ("path", .str "/linkset/0/up/0/href"),
      ("value", .str dest)]]) }

/-- "Example (move a data resource to another container)" (identifier preserved): 204, a new
linkset ETag and `Link: <dest>; rel="up"`; the resource keeps its identifier and moved from one
items list to the other. -/
theorem move_preserving_example :
    let q := qMove "/alice/notes/shoppinglist.txt" "/alice/archive/"
    let (p, s') := serve toyPol s1 q
    p.status == 204 && p.etag.isSome && hasLink p.links "up" "/alice/archive/" &&
    s'.has "/alice/notes/shoppinglist.txt" &&
    strIn "/alice/notes/shoppinglist.txt" (s'.itemsOf "/alice/archive/") &&
    !strIn "/alice/notes/shoppinglist.txt" (s'.itemsOf "/alice/notes/") &&
    serveOk toyPol anyCid s1 q = true := by decide +kernel

/-- "Example (move where the server assigns a new identifier)": 200, `Content-Location:
/alice/archive/shoppinglist.txt.meta`, and a linkset whose anchor is
`/alice/archive/shoppinglist.txt` with up `/alice/archive/`; the old identifier answers 301. -/
theorem move_renaming_example :
    let q := qMove "/alice/notes/shoppinglist.txt" "/alice/archive/"
    let (p, s') := serve toyPolRename s1 q
    p.status == 200 && p.contentLocation == some "/alice/archive/shoppinglist.txt.meta" &&
    (match p.body with
     | .json j => (parseLinkset j).any (fun x => strEq x.1 "/alice/archive/shoppinglist.txt" &&
         hasLink x.2 "up" "/alice/archive/")
     | _ => false) &&
    (serve toyPolRename s' { qGetFile with target := "/alice/notes/shoppinglist.txt" }).1.status == 301 &&
    serveOk toyPolRename anyCid s1 q = true := by decide +kernel

/-- The fixture with `/alice/notes/2026/` (for the cycle example). -/
def sCycle : Store :=
  { s1 with res := (s1.res.map (fun r => if strEq r.uri "/alice/notes/" then
      { r with items := r.items ++ ["/alice/notes/2026/"] } else r)) ++
      [cont "/alice/notes/2026/" (some "/alice/notes/") []] }

/-- "Example (move a container into one of its own descendants)": 409 Conflict, nothing
changes. -/
theorem move_cycle_example :
    let q := qMove "/alice/notes/" "/alice/notes/2026/"
    (serve toyPol sCycle q).1.status == 409 && serveOk toyPol anyCid sCycle q = true := by
  decide +kernel

/-- Moving a container moves its descendants with it (preserving identifiers). -/
theorem move_container :
    let q := qMove "/alice/notes/" "/alice/archive/"
    let (p, s') := serve toyPol s1 q
    p.status == 204 && s'.isDescendant "/alice/notes/todo.json" "/alice/archive/" &&
    serveOk toyPol anyCid s1 q = true := by decide +kernel

/-- Moving a container with renaming relocates the whole subtree. -/
theorem move_container_renaming :
    let q := qMove "/alice/notes/" "/alice/archive/"
    let (p, s') := serve toyPolRename s1 q
    p.status == 200 && s'.has "/alice/archive/notes/todo.json" && !s'.has "/alice/notes/todo.json" &&
    containmentIntegrity s' && serveOk toyPolRename anyCid s1 q = true := by decide +kernel

/-- Destination not a container, server without move support, unauthorized mover: rejected. -/
theorem move_rejections :
    (serve toyPol s1 (qMove "/alice/notes/shoppinglist.txt" "/alice/personalinfo.json")).1.status = 409 ∧
    (serve toyPolNoMove s1 (qMove "/alice/notes/shoppinglist.txt" "/alice/archive/")).1.status = 409 ∧
    serveOk toyPolNoMove anyCid s1 (qMove "/alice/notes/shoppinglist.txt" "/alice/archive/") = true ∧
    (serve toyPol s1 (qMove "/alice/notes/shoppinglist.txt" "/alice/missing/")).1.status = 409 := by
  decide +kernel

/-- 8.6 authorization: bob may create in the archive but not delete the shopping list (and may not
update its linkset): the move is refused (403) and nothing changes. -/
theorem move_needs_both_authorizations :
    let q := { qMove "/alice/notes/shoppinglist.txt" "/alice/archive/" with agent := some bob }
    (serve toyPol s1 q).1.status == 403 && serveOk toyPol anyCid s1 q = true := by decide +kernel

/-- A patch removing the up link is refused (8.6). -/
def qRemoveUp : Req :=
  { qMove "/alice/notes/shoppinglist.txt" "" with
    body := .json (.arr [.obj [("op", .str "replace"), ("path", .str "/linkset/0/up"),
      ("value", .arr [])]]) }

theorem move_remove_up :
    let q := qRemoveUp
    (serve toyPol s1 q).1.status == 409 && serveOk toyPol anyCid s1 q = true := by decide +kernel

/-- A guarded move (RFC 6902 `test` on the current up target, 8.6 note) fails when the guard
fails. -/
def qGuarded : Req :=
  { qMove "/alice/notes/shoppinglist.txt" "" with
    body := .json (.arr [
      .obj [("op", .str "test"), ("path", .str "/linkset/0/up/0/href"), ("value", .str "/alice/")],
      .obj [("op", .str "replace"), ("path", .str "/linkset/0/up/0/href"),
        ("value", .str "/alice/archive/")]]) }

theorem move_guarded :
    let q := qGuarded
    (serve toyPol s1 q).1.status == 409 := by decide +kernel

/-- The move is reported by a single Move activity with origin and target (8.6, 9.2.3). -/
theorem move_activity :
    let (_, s') := serve toyPol s1 (qMove "/alice/notes/shoppinglist.txt" "/alice/archive/")
    s'.events.length == 1 && s'.events.all (eventConsistent s') = true := by decide +kernel

/-! ## 5.1.2 Storage description -/

/-- GET of the storage URI returns a conforming storage description in `application/cid`,
advertising MoveResource and the notification service. -/
theorem storage_description_served :
    let q : Req := { method := .GET, target := "https://storage.example/", agent := some alice }
    let (p, _) := serve toyPol s1 q
    p.status == 200 && p.contentType.any (fun m => strEq m.type cidMediaType) &&
    (match p.body with
     | .json d => conformingStorageDescription toyUriRef anyCid "https://storage.example/" "/" d &&
         moveCapabilityTruthfulB toyPol.move d && c9_1_advertised toyUriRef true d
     | _ => false) &&
    serveOk toyPol anyCid s1 q = true := by decide +kernel

/-- Without move support the description has no MoveResource capability (8.6 "MUST NOT describe a
MoveResource capability"). -/
theorem storage_description_no_move :
    moveCapabilityTruthfulB toyPolNoMove.move (storageDescription toyPolNoMove s1) = true ∧
    describesMove (storageDescription toyPolNoMove s1) = false := by decide +kernel

/-! ## 7.1.4: the example container representation and its RDF tabs -/

/-- 7.1.4, tab application/ld+json (LWS profile). -/
def example714 : Json :=
  .obj [("@context", .str lwsProfile), ("id", .str "/alice/notes/"), ("type", .str "Container"),
    ("totalItems", .num 2),
    ("items", .arr [
      .obj [("type", .str "DataResource"), ("id", .str "/alice/notes/shoppinglist.txt"),
        ("representations", .arr [.obj [("format", .str "text/plain"), ("size", .num 47)]]),
        ("modified", .str "2025-11-24T12:00:00Z")],
      .obj [("type", .arr [.str "DataResource", .str "http://example.org/customType"]),
        ("id", .str "/alice/notes/todo.json"),
        ("representations", .arr [.obj [("format", .str "application/json"), ("size", .num 2048)]]),
        ("modified", .str "2025-11-24T13:00:00Z")]])]

theorem example714_valid :
    validContainerRep toyUri true example714 = true ∧
    conformsLwsProfileJson toyUri (fun _ => true) example714 = true := by decide

/-- The reference server's listing of the fixture coincides with the example (except the size of
`todo.json`, whose 2048-byte content the fixture does not reproduce). -/
theorem example714_matches_server :
    listedIds (containerRep s1 "/alice/notes/" (s1.itemsOf "/alice/notes/")) = listedIds example714 ∧
    (((containerRep s1 "/alice/notes/" (s1.itemsOf "/alice/notes/")).getArr "items").head?.any
      (fun x => x.beq ((example714.getArr "items").head?.getD .null))) = true := by decide +kernel

/-- 7.1.4, tab application/n-triples. -/
def example714nt : List Triple :=
  let N := "https://storage.example/alice/notes/"
  let S := N ++ "shoppinglist.txt"
  let T := N ++ "todo.json"
  [⟨.iri N, rdfType, .iri (lws "Container")⟩,
   ⟨.iri N, lws "totalItems", .lit "2" (xsd "integer")⟩,
   ⟨.iri N, lws "items", .iri S⟩,
   ⟨.iri N, lws "items", .iri T⟩,
   ⟨.iri S, rdfType, .iri (lws "DataResource")⟩,
   ⟨.iri S, lws "representations", .bnode "shoppinglist"⟩,
   ⟨.iri S, dcterms "modified", .lit "2025-11-24T12:00:00Z" (xsd "dateTime")⟩,
   ⟨.bnode "shoppinglist", dcterms "format", .lit "text/plain" (xsd "string")⟩,
   ⟨.bnode "shoppinglist", schemaSize, .lit "47" (xsd "long")⟩,
   ⟨.iri T, rdfType, .iri (lws "DataResource")⟩,
   ⟨.iri T, rdfType, .iri "http://example.org/customType"⟩,
   ⟨.iri T, lws "representations", .bnode "todo"⟩,
   ⟨.iri T, dcterms "modified", .lit "2025-11-24T13:00:00Z" (xsd "dateTime")⟩,
   ⟨.bnode "todo", dcterms "format", .lit "application/json" (xsd "string")⟩,
   ⟨.bnode "todo", schemaSize, .lit "2048" (xsd "long")⟩]

/-- 10.1.1: the N-Triples tab is RDF isomorphic to the JSON-LD tab (blank nodes `b0.0 ↦
shoppinglist`, `b1.0 ↦ todo`), under the term mapping of the LWS context read off the tabs. -/
theorem example714_isomorphic :
    conformsLwsProfileRdf toyUri "https://storage.example/alice/notes/" example714 example714nt
      [("b0.0", "shoppinglist"), ("b1.0", "todo")] = true := by decide +kernel

/-! ## Section 9: notifications from server events, subscriptions -/

/-- The Create event of the POST example becomes a valid notification (9.2), and is deliverable
to a subscriber of `/alice/notes/` who may read it (9.3.2, 9.3.3), but not to one who may not. -/
theorem create_notification :
    let (_, s') := serve toyPol s1 { qPostData with hint := some "meeting.txt" }
    (s'.events.map (fun e => activityOf e "urn:uuid:1" "2026-03-26T10:30:00Z")).all
      (fun a => validNotification toyUriRef (fun _ => true) (notificationOf s'.storage [a])) &&
    s'.events.all (eventConsistent s') &&
    s'.events.all (deliverable s' toyAuth ⟨alice, "WebhookSubscription", ["/alice/notes/"], "urn:s:1"⟩) &&
    !s'.events.any (deliverable s' toyAuth ⟨bob, "WebhookSubscription", ["/alice/notes/"], "urn:s:2"⟩)
      = true := by decide +kernel

/-- 9.3.3: bob's subscription to `/alice/notes/` and `/alice/notes/todo.json` is refused (he may
not read the to-do list); alice's is accepted with a 9.3.4-valid response. -/
theorem subscription_authorization :
    let body := example7.set "topic" (.arr [.str "/alice/notes/", .str "/alice/notes/todo.json"])
    let toyUri' : UriSyntax := { toyUri with isUri := toyUri.isUriRef }
    (subscribe toyUri' ["WebhookSubscription"] toyAuth (some bob) lwsJsonLd body "urn:s:3").1.status == 403 &&
    (subscribe toyUri' ["WebhookSubscription"] toyAuth (some alice) lwsJsonLd body "urn:s:4").1.status == 201 &&
    validSubscriptionResponse toyUri body
      (subscribe toyUri' ["WebhookSubscription"] toyAuth (some alice) lwsJsonLd body "urn:s:4").1 &&
    (subscribe toyUri' ["WebhookSubscription"] toyAuth (some alice) ⟨"application/json", none⟩ body
      "urn:s:5").1.status == 400 = true := by decide +kernel

/-- 9.3.2: a container subscription covers transitively contained resources; a data resource
subscription covers only itself. -/
theorem subscription_scope :
    inScope sCycle "/alice/" "/alice/notes/2026/" = true ∧
    inScope s1 "/alice/notes/todo.json" "/alice/notes/shoppinglist.txt" = false := by decide +kernel

/-- 9.3.3: a subscription may be terminated only once every topic is unreadable. -/
theorem subscription_termination :
    mayTerminate toyAuth ⟨bob, "WebhookSubscription", ["/alice/notes/", "/alice/"], "urn:s:6"⟩ = false ∧
    mayTerminate toyAuth ⟨bob, "WebhookSubscription", ["/alice/"], "urn:s:7"⟩ = true := by decide

end Owl2Verify.SemWeb.Full.Lws
