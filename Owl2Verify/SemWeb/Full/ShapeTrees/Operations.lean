import Owl2Verify.SemWeb.Full.ShapeTrees.Algorithms
/-!
  Owl2Verify.SemWeb.Full.ShapeTrees.Operations

  Section 3.1 (the two `Link` advertising MUSTs), section 5 "Shape Tree Operations" (Discover,
  Plant, Unplant, Create, Update, Delete; client side and server side), shape tree consistency
  (section 1 and section 2), and a reference server `handle` that dispatches HTTP requests to
  the server sequences, with proofs that it meets the MUST clauses.

  HTTP is the parameter model of `Base`; a client sees the server only as a function from
  requests to responses (`Net`).
-/

namespace Owl2Verify.SemWeb.Full.ShapeTrees

/-- What a client can do: send a request, get a response. -/
abbrev Net := Request → Response

/-! ## 5.1 Discover Shape Tree -/

/-- 5.1 output: the manager, or the finding that the resource is unmanaged. `invalid` covers a
    manager resource that exists but does not hold a valid manager (the text is silent). -/
inductive DiscoverResult where
  | unmanaged
  | managed (m : Manager)
  | invalid (managerUri : IRI)
  deriving DecidableEq, Repr

/-- A valid shape tree manager at `muri` in a response body. -/
def validManager (g : Graph) (muri : IRI) : Option Manager :=
  match parseManager g muri with
  | some m => if m.wf then some m else none
  | none => none

/-- 5.1 Discover Shape Tree, input `RESOURCEURI`.
    1. "Perform an HTTP HEAD or GET on the provided `RESOURCEURI`" (`useGet` picks one);
    2. "Let `MANAGERURI` be the URI of a shape tree manager associated with `RESOURCEURI` with a
       Link relation type of `https://w3id.org/shapetrees#managedBy`";
    3. "If `MANAGERURI` is missing, the resource at `RESOURCEURI` is not a managed resource";
    4. "Perform an HTTP GET on `MANAGERURI`";
    5. "If a corresponding resource at `MANAGERURI` is not found, it MUST be considered an
       unmanaged resource";
    5'. "If `MANAGERURI` contains a valid shape tree manager, the resource at `RESOURCEURI` MUST
       be considered a managed resource".
    The manager URI is returned as well (the Plant client needs it). -/
def discover (net : Net) (useGet : Bool) (u : IRI) : DiscoverResult × Option IRI :=
  let r1 := net { method := if useGet then .get else .head, target := u }
  match linkTarget? r1.links (st .managedBy) with
  | none => (.unmanaged, none)
  | some muri =>
    let r2 := net { method := .get, target := muri }
    if r2.status == .notFound then (.unmanaged, some muri)
    else
      match r2.body with
      | .rdf g =>
        match validManager g muri with
        | some m => (.managed m, some muri)
        | none => (.invalid muri, some muri)
      | _ => (.invalid muri, some muri)

/-- 5.1 step 5 (MUST): a manager URI that is not found means an unmanaged resource. -/
theorem discover_notFound (net : Net) (useGet : Bool) (u muri : IRI)
    (h1 : linkTarget? (net { method := if useGet then .get else .head, target := u }).links
      (st .managedBy) = some muri)
    (h2 : (net { method := .get, target := muri }).status = .notFound) :
    (discover net useGet u).1 = .unmanaged := by
  simp [discover, h1, h2]

/-- 5.1 step 5' (MUST): a valid manager means a managed resource. -/
theorem discover_valid (net : Net) (useGet : Bool) (u muri : IRI) (g : Graph) (m : Manager)
    (h1 : linkTarget? (net { method := if useGet then .get else .head, target := u }).links
      (st .managedBy) = some muri)
    (h2 : (net { method := .get, target := muri }).status ≠ .notFound)
    (h3 : (net { method := .get, target := muri }).body = .rdf g)
    (h4 : validManager g muri = some m) :
    (discover net useGet u).1 = .managed m := by
  have h2' : ((net { method := .get, target := muri }).status == .notFound) = false := by
    cases hs : (net { method := .get, target := muri }).status <;> simp_all
  simp [discover, h1, h2', h3, h4]

/-- 5.1 step 3: no `managedBy` link, no manager. -/
theorem discover_noLink (net : Net) (useGet : Bool) (u : IRI)
    (h1 : linkTarget? (net { method := if useGet then .get else .head, target := u }).links
      (st .managedBy) = none) :
    discover net useGet u = (.unmanaged, none) := by
  simp [discover, h1]

/-! ## 5.2 Plant Shape Tree (client side) -/

/-- Client failures. -/
inductive ClientFailure where
  | noManagerUri
  | notManaged
  | notExactlyOneAssignment
  deriving DecidableEq, Repr

/-- 5.2 client side, inputs `TR`, `TST`, optional `FN`.
    1. "Discover if `TR` is a managed resource. Let `MANAGERURI` be the URI of the Shape Tree
       Manager associated with `TR`";
    2. "Perform an HTTP `PUT` or `PATCH` on `MANAGERURI` to create or update the Shape Tree
       Manager for `TR`": add `ASN` with `assigns` = `TST`, `manages` = `TR`,
       `hasRootAssignment` = `ASN`, and, "If `TST` has an `st:shape`", `st:shape` = the shape of
       `TST` and `st:focusNode` = `FN`.
    A `PUT` with the whole updated manager is sent (a `PATCH` would carry a diff). -/
def plantClient (e : Env) (net : Net) (tr tst : IRI) (fn : Option IRI) :
    Except ClientFailure Request :=
  let (d, muri?) := discover net false tr
  match muri? with
  | none => .error .noManagerUri
  | some muri =>
    let existing := match d with
      | .managed m => m.assignments
      | _ => []
    let aid := e.freshAssignmentId muri existing
    let sh := (e.tree? tst).bind (·.shape)
    let asn : Assignment :=
      { id := aid, assigns := tst, manages := tr, hasRootAssignment := aid, shape := sh,
        focusNode := if sh.isSome then fn else none }
    .ok { method := .put, target := muri,
          body := .rdf (Manager.toGraph { uri := muri, assignments := existing ++ [asn] }) }

/-! ## 5.3 Unplant Shape Tree (client side) -/

/-- 5.3 client side, inputs `TR`, `TST`.
    1. "Let `MANAGER` be the Shape Tree Manager returned from Discover with inputs: `TR`";
    2. "Return failure if `MANAGER` has zero or more than one shape tree assignments where
       `st:assigns` is `TST`";
    3. "If `MANAGER` has a single shape tree assignment: Perform an HTTP `DELETE` on `MANAGER`";
    4. "If `MANAGER` has more than one shape tree assignment ... Perform an HTTP `PUT` or `PATCH`
       on `MANAGER` to remove `ASN`". -/
def unplantClient (net : Net) (tr tst : IRI) : Except ClientFailure Request :=
  match (discover net false tr).1 with
  | .managed m =>
    match m.assignments.filter (·.assigns == tst) with
    | [asn] =>
      if m.assignments.length == 1 then .ok { method := .delete, target := m.uri }
      else .ok { method := .put, target := m.uri,
                 body := .rdf (Manager.toGraph
                   { m with assignments := m.assignments.filter (· != asn) }) }
    | _ => .error .notExactlyOneAssignment
  | _ => .error .notManaged

/-! ## 5.4 - 5.6 Create, Update, Delete Managed Instance (client side) -/

/-- 5.4 client side: "Perform an HTTP `POST`, `PUT`, or `PATCH` in or on `TR` to create the
    managed instance including: an HTTP `Link` header with the relation of
    `https://w3id.org/shapetrees#TargetShapeTree` if `SHAPETREEURI` is provided; an HTTP `Link`
    header with the relation of `https://w3id.org/shapetrees#FocusNode` if `FNURI` is
    provided" (`SHAPETREEURI` and `FNURI` read as the inputs `TST` and `FN`). `extra` carries
    other headers (e.g. `rel="type"`). -/
def createClient (m : Method) (tr : IRI) (tst fn : Option IRI) (body : Body)
    (extra : List Link := []) : Request :=
  { method := m, target := tr, body := body,
    links := extra ++
      (match tst with | some t => [{ target := t, rel := st .TargetShapeTree }] | none => []) ++
      (match fn with | some f => [{ target := f, rel := st .FocusNode }] | none => []) }

/-- 5.5 client side: "Perform an HTTP `PUT` or `PATCH` on an existing resource `TR`". -/
def updateClient (tr : IRI) (body : Body) : Request := { method := .put, target := tr, body := body }

/-- 5.6 client side: "Perform an HTTP `DELETE` on an existing resource `TR`". -/
def deleteClient (tr : IRI) : Request := { method := .delete, target := tr }

/-! ## 5.2 / 5.3 server side -/

/-- Server outcome: new state (unchanged on failure) and response. -/
abbrev Outcome := Server × Response

/-- 5.2 and 5.3 server side (the two sequences are the same), input `REQ` on `MANAGERURI`.
    1. "Let `MANAGER` be the shape tree manager target of `REQ`";
    2. "Let `R` be the primary resource directly associated with `MANAGER`";
    3. "Let `UMR` be the updated shape tree manager in the body of `REQ`" (empty for `DELETE`);
    4. "Let `EMR` be the existing shape tree manager resource on the server";
    5-6. `ADDED`, `REMOVED` (compared by assignment IRI);
    7. "If `REMOVED` is not empty, the server must unplant the shape tree assignments that have
       been removed": Unassign (6.2) with inputs `ASN`, `R` for each; 5.3 description: "This
       operation will fail immediately if the shape tree to unplant is not the root shape tree
       assignment";
    8. "For each shape tree assignment `ASN` in `ADDED`: Call Assign Shape Tree to Resource with
       inputs: `UMR`, `ASN`, `ASN`, `R`, `NULL`".
    Failure leaves the state unchanged and answers `rejected`. -/
def managerUpdate (e : Env) (rd : Reading) (s : Server) (muri : IRI) (umr : List Assignment) :
    Outcome :=
  match e.primaryOf muri with
  | none => (s, { status := .notFound })
  | some r =>
    let emr := match s.manager? r with
      | some m => m.assignments
      | none => []
    let added := umr.filter (fun a => !(emr.any (·.id == a.id)))
    let removed := emr.filter (fun a => !(umr.any (·.id == a.id)))
    if !(removed.all Assignment.isRoot) then (s, { status := .rejected })
    else
      let unplant (acc : Except Failure Server) (a : Assignment) : Except Failure Server :=
        match acc with
        | .error f => .error f
        | .ok s' => unassignResource e a.id s'.fuel r s'
      let plant (acc : Except Failure Server) (a : Assignment) : Except Failure Server :=
        match acc with
        | .error f => .error f
        | .ok s' => assignResource e rd (RootRef.ofAssignment a) s'.fuel (some a) r none s'
      match added.foldl plant (removed.foldl unplant (.ok s)) with
      | .ok s' => (s', { status := .noContent })
      | .error _ => (s, { status := .rejected })

/-- 5.2 server side. -/
def plantServer (e : Env) (rd : Reading) (s : Server) (muri : IRI) (umr : List Assignment) :
    Outcome := managerUpdate e rd s muri umr

/-- 5.3 server side. -/
def unplantServer (e : Env) (rd : Reading) (s : Server) (muri : IRI) (umr : List Assignment) :
    Outcome := managerUpdate e rd s muri umr

/-- The two server sequences of 5.2 and 5.3 are the same procedure. -/
theorem plantServer_eq_unplantServer : @plantServer = @unplantServer := rfl

/-! ## 5.4 Create Managed Instance (server side) -/

/-- Resource type of a resource to be created: `rel="type"` `ldp:Container` /
    `ldp:BasicContainer` gives a container, a binary body a non-RDF resource. -/
def typeOfRequest (req : Request) : ResourceType :=
  if (linkTargets req.links "type").any (fun t => t == ldpContainer || t == ldpBasicContainer)
  then .container
  else match req.body with
    | .binary => .nonRDF
    | _ => .resource

/-- 5.4 server side step "Let `CASN` be the shape tree assignment whose shape tree `CASNST`
    manages the allowed members of `PC` via `CASNST st:contains`": the first assignment of the
    parent's manager whose tree has a non-empty `st:contains`. -/
def containingAssignment (e : Env) (s : Server) (pc : IRI) : Option (Assignment × ShapeTree) :=
  match s.manager? pc with
  | none => none
  | some m =>
    (m.assignments.filterMap (fun a => match e.tree? a.assigns with
      | some t => if t.contains.isEmpty then none else some (a, t)
      | none => none)).head?

/-- Add a resource and its containment pair. -/
def Server.addRes (s : Server) (r : Res) (pc : IRI) : Server :=
  { s with resources := s.resources ++ [r], members := s.members ++ [(pc, r.uri)] }

/-- 5.4 server side, input `REQ` (target `TR`, parent `PC`).
    1. "Let `TR` be the proposed resource from `REQ`";
    2. "Let `TST` be the value of an optionally provided HTTP `Link` header with the relation of
       `https://w3id.org/shapetrees#TargetShapeTree`";
    3. "Let `FN` be ... `https://w3id.org/shapetrees#FocusNode`";
    4. "Let `PC` be the parent container for `TR`";
    5. `CASN`; "If `CASN` is not found, the request can be passed through";
    6. "Call Validate Contained Resource with inputs: `CASNST`, `TR`, `TST`, `FN`; Let `AVR` be
       the positive validation result returned" (a negative result rejects the request);
    7. "Create `TR`";
    8. "Call Assign Shape Tree to Resource with inputs: `NULL`, `CASN st:hasRootAssignment`,
       `CASN`, `TR`, `AVR`". -/
def createServer (e : Env) (rd : Reading) (s : Server) (req : Request) (tr pc : IRI) : Outcome :=
  let r : Res := { uri := tr, name := e.nameOf tr, rtype := typeOfRequest req, body := req.body }
  let tst := linkTarget? req.links (st .TargetShapeTree)
  let fn := linkTarget? req.links (st .FocusNode)
  match s.res? pc with
  | none => (s, { status := .notFound })
  | some pcr =>
    if pcr.rtype != .container then (s, { status := .rejected })
    else
      match containingAssignment e s pc with
      | none => (s.addRes r pc, { status := .created })
      | some (casn, casnst) =>
        let avr := validateContainedResource e casnst r tst fn
        if !avr.valid then (s, { status := .rejected })
        else
          let s1 := s.addRes r pc
          let rt : RootRef := match s.findAssignment casn.hasRootAssignment with
            | some a => RootRef.ofAssignment a
            | none => { id := casn.hasRootAssignment, manages := none, assigns := casn.assigns }
          match assignResource e rd rt s1.fuel (some casn) tr (some avr) s1 with
          | .ok s2 => (s2, { status := .created })
          | .error _ => (s, { status := .rejected })

/-! ## 5.5 Update, 5.6 Delete Managed Instance (server side) -/

/-- 5.5 server side, input `REQ` on `TR`.
    1. "Let `TR` be the target resource of `REQ`"; 2. "Let `UR` be the updated version of `TR` in
    the body of `REQ`"; 3. "Let `MR` be the shape tree manager associated with `TR`"; 4. "If `MR`
    exists: For each shape tree assignment `ASN` in `MR`: Call Validate Resource with inputs:
    `ASN st:assigns`, `UR`, `ASN st:focusNode`" (a failure rejects the update); 5. "Update
    resource `TR` with `UR`". -/
def updateServer (e : Env) (s : Server) (tr : Res) (body : Body) : Outcome :=
  let ur := { tr with body := body }
  let ok := match s.manager? tr.uri with
    | none => true
    | some mr => mr.assignments.all fun a => match e.tree? a.assigns with
        | some t => (validateResource e t ur a.focusNode).valid
        | none => false
  if ok then
    ({ s with resources := s.resources.map (fun x => if x.uri == tr.uri then ur else x) },
     { status := .noContent })
  else (s, { status := .rejected })

/-- 5.6 server side: "Let `TR` be the target resource of `REQ`. Delete resource `TR`: The Shape
    Tree Manager associated with `TR` MUST be removed with `TR`." Only `TR` and its containment
    pair are removed (deleting a non-empty container is left to the protocol). -/
def deleteServer (s : Server) (tr : IRI) : Outcome :=
  ({ resources := s.resources.filter (·.uri != tr),
     members := s.members.filter (·.2 != tr),
     managers := s.managers.filter (·.managed? != some tr) },
   { status := .noContent })

theorem find?_filter_none {α} (p q : α → Bool) (xs : List α) (h : ∀ x, q x = true → p x = false) :
    (xs.filter p).find? q = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : p x = true
    · have hq : q x = false := by
        cases hq : q x
        · rfl
        · have := h x hq; simp_all
      simp [List.filter, hp, hq, ih]
    · simp [List.filter, hp, ih]

/-- 5.6 (MUST): after Delete, `TR` has no shape tree manager. -/
theorem deleteServer_removes_manager (s : Server) (tr : IRI) :
    (deleteServer s tr).1.manager? tr = none := by
  unfold deleteServer Server.manager?
  apply find?_filter_none
  intro m h
  simp_all

/-- 5.5: an accepted update passed Validate Resource for every assignment of the resource. -/
theorem updateServer_validated (e : Env) (s : Server) (tr : Res) (body : Body) (mr : Manager)
    (hm : s.manager? tr.uri = some mr)
    (hacc : (updateServer e s tr body).2.status = .noContent) :
    ∀ a ∈ mr.assignments, ∃ t, e.tree? a.assigns = some t ∧
      (validateResource e t { tr with body := body } a.focusNode).valid = true := by
  intro a ha
  unfold updateServer at hacc
  simp only [hm] at hacc
  by_cases hall : (mr.assignments.all fun a => match e.tree? a.assigns with
      | some t => (validateResource e t { tr with body := body } a.focusNode).valid
      | none => false) = true
  · rw [List.all_eq_true] at hall
    have := hall a ha
    cases ht : e.tree? a.assigns with
    | none => simp [ht] at this
    | some t => exact ⟨t, rfl, by simpa [ht] using this⟩
  · simp [hall] at hacc

/-! ## 3.1 Link advertising, and the reference HTTP server -/

/-- 3.1 (MUST): "The server MUST advertise the URI of the shape tree manager for a given
    resource by responding to HTTP requests of that resource with an included HTTP Link header
    with a rel value of `https://w3id.org/shapetrees#managedBy` and the manager resource as the
    link target." Checked on `GET` and `HEAD`, for every resource the server has. -/
def AdvertisesManagedBy (net : Net) (resources : List IRI) (managerUriOf : IRI → IRI) : Prop :=
  ∀ u ∈ resources, ∀ m ∈ [Method.get, Method.head],
    { target := managerUriOf u, rel := st .managedBy } ∈ (net { method := m, target := u }).links

/-- 3.1 (MUST): "Conversely, the server MUST advertise the URI of the resource managed by a shape
    tree manager by responding to HTTP requests of the manager resource with an included HTTP
    Link header with a rel value of `https://w3id.org/shapetrees#manages` and the managed
    resource as the link target." -/
def AdvertisesManages (net : Net) (managed : List IRI) (managerUriOf : IRI → IRI) : Prop :=
  ∀ r ∈ managed, ∀ m ∈ [Method.get, Method.head],
    { target := r, rel := st .manages } ∈ (net { method := m, target := managerUriOf r }).links

/-- `GET` / `HEAD` on a resource or on a manager. -/
def respondRead (e : Env) (s : Server) (u : IRI) (withBody : Bool) : Response :=
  match e.primaryOf u with
  | some r =>
    match s.manager? r with
    | some m => { status := .ok, links := [{ target := r, rel := st .manages }],
                  body := if withBody then .rdf m.toGraph else .none }
    | none => { status := .notFound }
  | none =>
    match s.res? u with
    | some x => { status := .ok, links := [{ target := e.managerUriOf u, rel := st .managedBy }],
                  body := if withBody then x.body else .none }
    | none => { status := .notFound }

/-- Updated manager in a request body (`PATCH` bodies are read as the whole updated manager). -/
def umrOf (req : Request) : Option (List Assignment) :=
  match req.method, req.body with
  | .delete, _ => some []
  | _, .rdf g => (parseManager g req.target).map (·.assignments)
  | _, _ => none

/-- The reference server: one HTTP request, dispatched to 5.x server sides. -/
def handle (e : Env) (rd : Reading) (s : Server) (req : Request) : Outcome :=
  match req.method with
  | .get => (s, respondRead e s req.target true)
  | .head => (s, respondRead e s req.target false)
  | _ =>
    match e.primaryOf req.target with
    | some _ =>
      match req.method, umrOf req with
      | .post, _ => (s, { status := .rejected })
      | _, some umr => managerUpdate e rd s req.target umr
      | _, none => (s, { status := .rejected })
    | none =>
      match s.res? req.target, req.method with
      | some x, .post =>
        if x.rtype == .container then createServer e rd s req (e.mintChild req.target req.links) req.target
        else (s, { status := .rejected })
      | some x, .delete => deleteServer s x.uri
      | some x, _ => updateServer e s x req.body
      | none, .delete => (s, { status := .notFound })
      | none, .post => (s, { status := .notFound })
      | none, _ =>
        match e.parentOf req.target with
        | some pc => createServer e rd s req req.target pc
        | none => (s, { status := .rejected })

/-- The client's view of a server state. -/
def Server.net (e : Env) (rd : Reading) (s : Server) : Net := fun req => (handle e rd s req).2

theorem respondRead_managedBy (e : Env) (s : Server) (u : IRI) (b : Bool)
    (hnot : e.primaryOf u = none) (hu : (s.res? u).isSome) :
    { target := e.managerUriOf u, rel := st .managedBy } ∈ (respondRead e s u b).links := by
  unfold respondRead
  rw [hnot]
  cases h : s.res? u with
  | none => simp [h] at hu
  | some x => simp

/-- 3.1: the reference server advertises `st:managedBy` on every resource that is not itself a
    manager resource. -/
theorem handle_advertises_managedBy (e : Env) (rd : Reading) (s : Server) (us : List IRI)
    (hnot : ∀ u ∈ us, e.primaryOf u = none) (hex : ∀ u ∈ us, (s.res? u).isSome) :
    AdvertisesManagedBy (s.net e rd) us e.managerUriOf := by
  intro u hu m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact respondRead_managedBy e s u true (hnot u hu) (hex u hu)
  · exact respondRead_managedBy e s u false (hnot u hu) (hex u hu)

/-- 3.1: the reference server advertises `st:manages` on every manager resource (given that the
    server can map the manager URI back to its resource, as `Env.WF` requires). -/
theorem handle_advertises_manages (e : Env) (rd : Reading) (s : Server) (rs : List IRI)
    (hpm : ∀ r ∈ rs, e.primaryOf (e.managerUriOf r) = some r)
    (hm : ∀ r ∈ rs, (s.manager? r).isSome) :
    AdvertisesManages (s.net e rd) rs e.managerUriOf := by
  intro r hr m hmeth
  have hp := hpm r hr
  have hmr := hm r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmeth
  cases h : s.manager? r with
  | none => simp [h] at hmr
  | some mg =>
    rcases hmeth with rfl | rfl <;> simp [Server.net, handle, respondRead, hp, h]

/-- Under `Env.WF` the hypothesis of `handle_advertises_manages` on manager URIs holds for every
    resource. -/
theorem Env.WF.primary_all {e : Env} (h : e.WF) (rs : List IRI) :
    ∀ r ∈ rs, e.primaryOf (e.managerUriOf r) = some r := fun r _ => h.primary_manager r

/-! ## Shape tree consistency (1, 2) -/

/-- An assignment is satisfied: its tree resolves, the assignment agrees with the tree (3.2),
    and the managed resource passes Validate Resource (6.4) with the assignment's focus node. -/
def assignmentOk (e : Env) (s : Server) (a : Assignment) : Bool :=
  match s.res? a.manages, e.tree? a.assigns with
  | some r, some t => a.agreesWith t && (validateResource e t r a.focusNode).valid
  | _, _ => false

/-- 2: "If shape tree `S1` `st:contains` shape tree `S2`, `S1` describes a container that
    contains another managed resource described by `S2`": each member of a container managed by
    `S1` (with a non-empty `st:contains`) has an assignment to one of the trees `S1` contains,
    in the same planted hierarchy (`st:hasRootAssignment`). -/
def memberOk (e : Env) (s : Server) (a : Assignment) (child : IRI) : Bool :=
  match e.tree? a.assigns with
  | none => false
  | some t =>
    t.contains.isEmpty ||
    match s.manager? child with
    | none => false
    | some mc => mc.assignments.any fun b =>
        t.contains.contains b.assigns && b.hasRootAssignment == a.hasRootAssignment

/-- 2: "An { `ST` `rdfs:label` `L` } triple indicates that there is at most one corresponding
    managed resource `R` in `STI` and it has the name `L`": among the members of a container,
    at most one is assigned a labelled tree `ST2` of the hierarchy. -/
def staticOk (e : Env) (s : Server) (a : Assignment) : Bool :=
  match e.tree? a.assigns with
  | none => false
  | some t => t.contains.all fun c => match e.tree? c with
    | some ct =>
      ct.label.isNone ||
      ((s.children a.manages).filter (fun u => match s.manager? u with
        | some m => m.assignments.any (fun b => b.assigns == c && b.hasRootAssignment == a.hasRootAssignment)
        | none => false)).length ≤ 1
    | none => true

/-- 1: "shape tree consistency", "a sort of type-safety of resource hierarchies": every manager
    is well-formed and stored where the server advertises it, no resource has two managers, every
    assignment is satisfied, and the physical hierarchy follows `st:contains` and
    `rdfs:label`. -/
def consistent (e : Env) (s : Server) : Bool :=
  atMostOneManagerEach s.managers &&
  s.managers.all (fun m => m.wf &&
    (match m.managed? with | some r => m.uri == e.managerUriOf r | none => false) &&
    m.assignments.all (assignmentOk e s) &&
    m.assignments.all (fun a => (s.children a.manages).all (memberOk e s a)) &&
    m.assignments.all (staticOk e s))

/-! ## Client operations run against the reference server -/

/-- 5.2: client side followed by the server's handling of its request. -/
def runPlant (e : Env) (rd : Reading) (s : Server) (tr tst : IRI) (fn : Option IRI) :
    Except ClientFailure Outcome :=
  (plantClient e (s.net e rd) tr tst fn).map (handle e rd s)

/-- 5.3: client side followed by the server's handling. -/
def runUnplant (e : Env) (rd : Reading) (s : Server) (tr tst : IRI) :
    Except ClientFailure Outcome :=
  (unplantClient (s.net e rd) tr tst).map (handle e rd s)

end Owl2Verify.SemWeb.Full.ShapeTrees
