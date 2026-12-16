import Owl2Verify.SemWeb.Full.Lws.Notify
/-!
  Owl2Verify.SemWeb.Full.Lws.Examples

  Linked Web Storage Protocol 1.0 (W3C Working Draft 03 December 2026): the document's examples
  of Sections 7 and 8 run on the reference server, and checks that the server satisfies every
  clause of `Lws.Clauses` on each of them (`serveOk`).

  The HTTP examples identify resources by paths (`/alice/notes/`); the model uses these paths as
  the resource identifiers, the storage URI being `https://storage.example/`.  Entity tags are
  numbers in the model (the examples' `"abc123456"` is a fixture's tag).  Expected values are
  taken from the example requests and responses in the document.
-/

namespace Owl2Verify.SemWeb.Full.Lws

/-! ## A toy RFC 6902 (replace and test operations only) for the examples -/

/-- Parse an array index (RFC 6901 `array-index`: digits). -/
def parseIdx (k : List Char) : Option Nat :=
  if k.isEmpty || !k.all isDigitC then none
  else some (k.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

/-- Split a character list at `/`. -/
def splitSlash : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | '/' :: cs, acc => acc.reverse :: splitSlash cs []
  | c :: cs, acc => splitSlash cs (c :: acc)

/-- Split a JSON Pointer (RFC 6901) into reference tokens (no `~` escapes). -/
def ptrTokens (cs : List Char) : List (List Char) :=
  match splitSlash cs [] with
  | [] :: ts => ts
  | ts => ts

/-- Replace the value at a pointer. -/
def setAt : List (List Char) → Json → Json → Option Json
  | [], _, v => some v
  | k :: ks, .obj kvs, v =>
    match kvs.find? (fun p => p.1.toList == k) with
    | some (_, x) => (setAt ks x v).map (fun x' =>
        .obj (kvs.map (fun p => if p.1.toList == k then (p.1, x') else p)))
    | none => none
  | k :: ks, .arr xs, v =>
    match parseIdx k with
    | some i => match xs[i]? with
      | some x => (setAt ks x v).map (fun x' => .arr (xs.set i x'))
      | none => none
    | none => none
  | _ :: _, _, _ => none

/-- The value at a pointer. -/
def getAt : List (List Char) → Json → Option Json
  | [], j => some j
  | k :: ks, .obj kvs => match kvs.find? (fun p => p.1.toList == k) with
    | some (_, x) => getAt ks x
    | none => none
  | k :: ks, .arr xs => match parseIdx k with
    | some i => match xs[i]? with
      | some x => getAt ks x
      | none => none
    | none => none
  | _ :: _, _ => none

/-- A toy JSON Patch: a sequence of `replace` and `test` operations (RFC 6902 4.3, 4.6). -/
def toyJsonPatch (doc patch : Json) : Option Json :=
  match patch with
  | .arr ops => ops.foldl (fun acc op => acc.bind (fun d =>
      match op.getStr? "op", op.getStr? "path", op.get? "value" with
      | some o, some p, some v =>
        if strEq o "replace" then setAt (ptrTokens p.toList) d v
        else if strEq o "test" then
          (match getAt (ptrTokens p.toList) d with
           | some x => if x.beq v then some d else none
           | none => none)
        else none
      | _, _, _ => none)) (some doc)
  | _ => none

/-! ## Fixtures: agents, policy, store -/

/-- The owner of the example storage. -/
def alice : Agent := "https://id.example/alice"
/-- Another agent with narrow permissions. -/
def bob : Agent := "https://id.example/bob"

/-- The access decisions of the examples (Section 4 parameter): alice may do everything; bob may
read `/alice/notes/` and the shopping list, and create in `/alice/archive/`; anonymous requests
are refused. -/
def toyAuth : Option Agent → Operation → String → Bool
  | some a, op, u =>
    strEq a alice ||
      (strEq a bob && ((op == .read && (strEq u "/alice/notes/" ||
        strEq u "/alice/notes/shoppinglist.txt")) ||
        (op == .create && strEq u "/alice/archive/")))
  | none, _, _ => false

/-- Drop a prefix (character-wise) of a string. -/
def dropPrefix (p s : String) : String := String.ofList (s.toList.drop p.length)

/-- The examples identify resources by paths, so the example server accepts URI references
where the document says "URI". -/
def toyUriRef : UriSyntax := { toyUri with isUri := toyUri.isUriRef }

/-- The example server: linkset URIs end in `.meta` (8.2, 8.3 examples); new identifiers append the
identity hint to the container (8.2); moves of both kinds, identifiers preserved; recursive
delete, linkset PUT and combined updates supported; listings paginated by 2 with `?page=n`
(1-based, 10.1.3.4); a webhook notification service (9.1). -/
def toyPol : Policy where
  uri := toyUriRef
  linksetOf u := u ++ ".meta"
  mint s c hint kind := c ++ (hint.getD ("r" ++ toString s.clock)) ++
    (if kind == .container then "/" else "")
  auth := toyAuth
  move := ⟨true, true, true⟩
  relocate u oldP dest := dest ++ dropPrefix oldP u
  recursiveDelete := true
  linksetPut := true
  setLinkset := true
  setLinkset501 := false
  hideExistence := false
  requireConditional := false
  jsonPatch := toyJsonPatch
  contentPatch _ _ _ := none
  clientModifiable rel := !strIn rel systemRels
  pageSize := some 2
  pageUri c n := c ++ "?page=" ++ toString (n + 1)
  timestamp _ := "2026-01-01T00:00:00Z"
  notification := some ("https://storage.example/notification/api", ["WebhookSubscription"])

/-- The same server, but identifiers derive from the hierarchy and are not preserved by moves
(8.6 second example, `"preservesIdentifier": false`). -/
def toyPolRename : Policy := { toyPol with move := ⟨true, true, false⟩ }

/-- The same server without move support. -/
def toyPolNoMove : Policy := { toyPol with move := ⟨false, false, true⟩ }

/-- A container fixture. -/
def cont (u : String) (p : Option String) (items : List String) : Res :=
  { uri := u, kind := .container, parent := p, items := items, modified := "2025-11-01T00:00:00Z",
    etag := 1, metaEtag := 1 }

/-- A data resource fixture. -/
def dat (u p fmt content mod : String) (types : List String := []) (etag : Nat := 1) : Res :=
  { uri := u, kind := .dataResource, parent := some p, content := content, format := fmt,
    userTypes := types, modified := mod, etag := etag, metaEtag := 3 }

/-- The example storage (Section 7.1.4 and 8): `/alice/notes/` with the shopping list and the
to-do list, `/alice/archive/`, `/alice/photos/` with five photos, `/alice/personalinfo.json`. -/
def s1 : Store where
  storage := "https://storage.example/"
  root := "/"
  clock := 10
  res := [
    cont "/" none ["/alice/"],
    cont "/alice/" (some "/") ["/alice/notes/", "/alice/archive/", "/alice/photos/",
      "/alice/personalinfo.json"],
    cont "/alice/notes/" (some "/alice/") ["/alice/notes/shoppinglist.txt", "/alice/notes/todo.json"],
    dat "/alice/notes/shoppinglist.txt" "/alice/notes/" "text/plain"
      "milk\neggs\nbread\nbutter\napples\norange juice\ntea\n" "2025-11-24T12:00:00Z" [] 5,
    dat "/alice/notes/todo.json" "/alice/notes/" "application/json" "{}" "2025-11-24T13:00:00Z"
      ["http://example.org/customType"],
    cont "/alice/archive/" (some "/alice/") [],
    cont "/alice/photos/" (some "/alice/") ["/alice/photos/vacation.jpg", "/alice/photos/portrait.png",
      "/alice/photos/sunset.jpg", "/alice/photos/p4.jpg", "/alice/photos/p5.jpg"],
    dat "/alice/photos/vacation.jpg" "/alice/photos/" "image/jpeg" "jpg" "2025-11-20T10:30:00Z",
    dat "/alice/photos/portrait.png" "/alice/photos/" "image/png" "png" "2025-11-21T14:15:00Z",
    dat "/alice/photos/sunset.jpg" "/alice/photos/" "image/jpeg" "jpg" "2025-11-22T09:00:00Z",
    dat "/alice/photos/p4.jpg" "/alice/photos/" "image/jpeg" "jpg" "2025-11-23T09:00:00Z",
    dat "/alice/photos/p5.jpg" "/alice/photos/" "image/jpeg" "jpg" "2025-11-23T10:00:00Z",
    dat "/alice/personalinfo.json" "/alice/" "application/json" "{\"name\":\"Alice\"}"
      "2025-11-01T00:00:00Z" [] 7]

/-- The fixture satisfies containment integrity (6.3). -/
theorem s1_integrity : containmentIntegrity s1 = true := by decide +kernel

/-- The fixture before `/alice/notes/` exists (for the 404 and container-creation examples). -/
def s0 : Store :=
  { s1 with res := (s1.res.filter (fun r => !hasPrefix "/alice/notes/" r.uri)).map (fun r =>
      if strEq r.uri "/alice/" then { r with items := strRemove "/alice/notes/" r.items } else r) }

theorem s0_integrity : containmentIntegrity s0 = true := by decide +kernel

/-! ## 8.2 Create -/

/-- 8.2 "Example (POST to create a new data resource)". -/
def qPostData : Req :=
  { method := .POST, target := "/alice/notes/", agent := some alice, contentType := some "text/plain",
    body := .text "milk\neggs\nbread\nbutter\napples\norange juice", hint := some "shoppinglist2.txt" }

/-- "Example (Response to POST — Data Resource)": 201, `Location`, `Link` linkset (with type),
up, type DataResource; the new resource is a member of the container. -/
theorem post_data_example :
    let (p, s') := serve toyPol s1 qPostData
    p.status == 201 && p.location == some "/alice/notes/shoppinglist2.txt" &&
    p.links.any (fun l => strEq l.rel "linkset" && strEq l.target "/alice/notes/shoppinglist2.txt.meta" &&
      l.attrs.any (fun a => strEq a.2 linksetMedia)) &&
    hasLink p.links "up" "/alice/notes/" &&
    hasLink p.links "type" "https://www.w3.org/ns/lws#DataResource" &&
    strIn "/alice/notes/shoppinglist2.txt" (s'.itemsOf "/alice/notes/") = true := by decide +kernel

theorem post_data_ok : serveOk toyPol anyCid s1 qPostData = true := by decide +kernel

/-- "Example (POST to a container that does not exist)": 404. -/
theorem post_missing_container :
    (serve toyPol s0 { qPostData with hint := some "x.txt" }).1.status = 404 ∧
    serveOk toyPol anyCid s0 { qPostData with hint := some "x.txt" } = true := by decide +kernel

/-- "Creating Containers" example: POST /alice/ with `Link: <lws#Container>; rel="type"`. -/
def qPostContainer : Req :=
  { method := .POST, target := "/alice/", agent := some alice, hint := some "notes",
    links := [⟨lws "Container", "type", []⟩] }

/-- "Example (Response to POST — container)": 201, `Location: /alice/notes/`, linkset
`/alice/notes/.meta`, up `/alice/`, type Container. -/
theorem post_container_example :
    let (p, s') := serve toyPol s0 qPostContainer
    p.status == 201 && p.location == some "/alice/notes/" &&
    hasLink p.links "linkset" "/alice/notes/.meta" && hasLink p.links "up" "/alice/" &&
    hasLink p.links "type" "https://www.w3.org/ns/lws#Container" &&
    s'.isContainer "/alice/notes/" = true := by decide +kernel

theorem post_container_ok : serveOk toyPol anyCid s0 qPostContainer = true := by decide +kernel

/-- A POST whose client links try to set `up`. -/
def qPostOverride : Req :=
  { qPostData with hint := some "y.txt",
                   links := [⟨"/alice/archive/", "up", []⟩, ⟨"https://x.example/l", "license", []⟩] }

/-- Client `up` and `type` links cannot override server-managed metadata (8.2). -/
theorem post_cannot_override :
    let (p, s') := serve toyPol s1 qPostOverride
    p.status == 201 && s'.parentOf "/alice/notes/y.txt" == some "/alice/notes/" &&
    serveOk toyPol anyCid s1 qPostOverride = true := by decide +kernel

/-! ## 8.3 Read -/

/-- "Example (GET a file)". -/
def qGetFile : Req :=
  { method := .GET, target := "/alice/notes/shoppinglist.txt", agent := some alice,
    accept := [⟨"text/plain", none⟩] }

/-- 200, `Content-Type: text/plain`, ETag, links linkset / up / type DataResource, storage link
(5.1.2). -/
theorem get_file_example :
    let (p, _) := serve toyPol s1 qGetFile
    p.status == 200 && p.contentType.any (fun m => strEq m.type "text/plain") && p.etag == some 5 &&
    hasLink p.links "linkset" "/alice/notes/shoppinglist.txt.meta" &&
    hasLink p.links "up" "/alice/notes/" &&
    hasLink p.links "type" "https://www.w3.org/ns/lws#DataResource" &&
    hasLink p.links storageRel "https://storage.example/" = true := by decide +kernel

theorem get_file_ok : serveOk toyPol anyCid s1 qGetFile = true := by decide +kernel

/-- HEAD returns the same headers without a body (8.3). -/
theorem head_file : c8_3_head (serve toyPol s1 qGetFile).1
    (serve toyPol s1 { qGetFile with method := .HEAD }).1 = true := by decide +kernel

/-- Conditional GET: 304 when the entity tag matches (8.3 "respond with 304 Not Modified"). -/
theorem get_not_modified :
    (serve toyPol s1 { qGetFile with ifNoneMatch := some 5 }).1.status = 304 := by decide +kernel

/-! ### Range requests (8.3, RFC 7233) and If-Modified-Since -/

/-- `Range: bytes=0-3` gives 206 with the first four octets and the complete length; the
clauses hold (`milk` is the start of the shopping list). -/
theorem get_range_first :
    let (p, _) := serve toyPol s1 { qGetFile with range := some [.span 0 (some 3)] }
    p.status == 206 && p.ranges == [(0, 3, "milk")] && p.completeLength.isSome := by
  decide +kernel

/-- `bytes=-4` (suffix), two ranges at once, an open-ended range, an unsatisfiable range (416),
and an invalid spec (ignored, 200): each is checked against the clauses. -/
theorem get_range_clauses :
    serveOk toyPol anyCid s1 { qGetFile with range := some [.suffix 4] } = true ∧
    serveOk toyPol anyCid s1 { qGetFile with range := some [.span 0 (some 1), .suffix 2] } = true ∧
    serveOk toyPol anyCid s1 { qGetFile with range := some [.span 5 none] } = true ∧
    serveOk toyPol anyCid s1 { qGetFile with range := some [.span 100000 none] } = true ∧
    serveOk toyPol anyCid s1 { qGetFile with range := some [.span 5 (some 2)] } = true := by
  decide +kernel

theorem get_range_unsatisfiable :
    (serve toyPol s1 { qGetFile with range := some [.span 100000 none] }).1.status = 416 ∧
    (serve toyPol s1 { qGetFile with range := some [.span 5 (some 2)] }).1.status = 200 := by
  decide +kernel

/-- A server whose date comparison says "not modified" answers `If-Modified-Since` with 304,
and not when an `If-None-Match` is present that does not match (RFC 9110 section 13.2.2). -/
def toyPolIms : Policy := { toyPol with notModifiedSince := fun _ _ => true }

def qIms : Req := { qGetFile with ifModifiedSince := some "2030-01-01T00:00:00Z" }

theorem get_if_modified_since :
    (serve toyPolIms s1 qIms).1.status = 304 ∧
    (serve toyPolIms s1 { qIms with ifNoneMatch := some 99 }).1.status = 200 ∧
    serveOk toyPolIms anyCid s1 qIms = true := by
  decide +kernel

/-- "Example (GET a container)" with the LWS profile media type. -/
def qGetNotes : Req :=
  { method := .GET, target := "/alice/notes/", agent := some alice, accept := [lwsJsonLd] }

/-- The listing has the two resources of the example, in a valid container representation, with
`Content-Type: application/ld+json; profile="https://www.w3.org/ns/lws/v1"`. -/
theorem get_container_example :
    let (p, _) := serve toyPol s1 qGetNotes
    p.status == 200 && p.contentType.any (fun m => m.beq lwsJsonLd) &&
    hasLink p.links "linkset" "/alice/notes/.meta" && hasLink p.links "up" "/alice/" &&
    hasLink p.links "type" "https://www.w3.org/ns/lws#Container" &&
    (match p.body with
     | .json j => validContainerRep toyUri true j &&
         listedIds j == ["/alice/notes/shoppinglist.txt", "/alice/notes/todo.json"] &&
         (j.get? "totalItems").any (fun t => t.beq (.num 2))
     | _ => false) = true := by decide +kernel

theorem get_container_ok : serveOk toyPol anyCid s1 qGetNotes = true := by decide +kernel

/-- 6.5: bob's listing of `/alice/notes/` shows the shopping list (which he may read) and not the
to-do list. -/
theorem listing_filtered :
    let (p, _) := serve toyPol s1 { qGetNotes with agent := some bob }
    (match p.body with
     | .json j => listedIds j == ["/alice/notes/shoppinglist.txt"]
     | _ => false) && serveOk toyPol anyCid s1 { qGetNotes with agent := some bob } = true := by
  decide +kernel

/-- 10.1.2: a client that admits only Turtle gets 406 from a server that produces only JSON-LD. -/
theorem turtle_only_406 :
    (serve toyPol s1 { qGetNotes with accept := [⟨"text/turtle", some lwsProfile⟩] }).1.status = 406 := by
  decide +kernel

/-! ## 10.1.3 Pagination (Example 10.1.3.4) -/

/-- First page of `/alice/photos/`: `first`, `last` (?page=3) and `next` (?page=2), no `prev`;
`totalItems` is the full count; two items. -/
theorem photos_first_page :
    let (p, _) := serve toyPol s1 { qGetNotes with target := "/alice/photos/" }
    p.status == 200 && hasLink p.links "first" "/alice/photos/?page=1" &&
    hasLink p.links "last" "/alice/photos/?page=3" && hasLink p.links "next" "/alice/photos/?page=2" &&
    !p.links.any (fun l => strEq l.rel "prev") &&
    (match p.body with
     | .json j => listedIds j == ["/alice/photos/vacation.jpg", "/alice/photos/portrait.png"] &&
         (j.get? "totalItems").any (fun t => t.beq (.num 5))
     | _ => false) &&
    serveOk toyPol anyCid s1 { qGetNotes with target := "/alice/photos/" } = true := by decide +kernel

/-- Middle page (?page=2): `first`, `prev` (?page=1), `next` (?page=3), `last` (?page=3). -/
theorem photos_middle_page :
    let q := { qGetNotes with target := "/alice/photos/?page=2" }
    let (p, _) := serve toyPol s1 q
    p.status == 200 && hasLink p.links "first" "/alice/photos/?page=1" &&
    hasLink p.links "prev" "/alice/photos/?page=1" && hasLink p.links "next" "/alice/photos/?page=3" &&
    hasLink p.links "last" "/alice/photos/?page=3" &&
    (match p.body with
     | .json j => listedIds j == ["/alice/photos/sunset.jpg", "/alice/photos/p4.jpg"]
     | _ => false) &&
    serveOk toyPol anyCid s1 q = true := by decide +kernel

/-- Last page (?page=3): no `next`. -/
theorem photos_last_page :
    let q := { qGetNotes with target := "/alice/photos/?page=3" }
    let (p, _) := serve toyPol s1 q
    !p.links.any (fun l => strEq l.rel "next") && paginationOk p.links 2 3 &&
    serveOk toyPol anyCid s1 q = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Lws
