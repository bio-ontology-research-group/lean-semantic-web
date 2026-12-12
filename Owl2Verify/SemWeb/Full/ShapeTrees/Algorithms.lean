import Owl2Verify.SemWeb.Full.ShapeTrees.Tree
/-!
  Owl2Verify.SemWeb.Full.ShapeTrees.Algorithms

  Section 6 "Shape Tree Algorithms": 6.1 Assign Shape Tree to Resource, 6.2 Unassign Shape Tree
  from Resource, 6.3 Validate Contained Resource, 6.4 Validate Resource; over an explicit model
  of a resource server (resources, containment, managers).

  Parameters (`Env`): the shape language (ShEx or SHACL single-node conformance), dereferencing
  of shape-tree IRIs, where a server keeps the manager of a resource, resource names and
  parents (URI parsing), minting of new resource and assignment IRIs.

  The algorithms as written cannot all be run (6.1 recurses on `R` instead of `CR`, uses `RST`
  and `RFN` before they are set, and makes every new assignment its own root).  `Reading` holds
  the choices; `repaired` is the reading used by the operations, `literal` follows the text
  where it can be followed (see Observations in the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.ShapeTrees

/-! ## Server model -/

/-- A resource on the server: URI, name (last path segment), type and body. -/
structure Res where
  uri : IRI
  name : String
  rtype : ResourceType
  body : Body := .none
  deriving DecidableEq, Repr

/-- The RDF content of a resource (empty for non-RDF resources). -/
def Res.graph (r : Res) : Graph :=
  match r.body with
  | .rdf g => g
  | _ => []

/-- Server state: resources, containment pairs (container, member) in listing order, and the
    stored shape tree managers. -/
structure Server where
  resources : List Res
  members : List (IRI × IRI) := []
  managers : List Manager := []
  deriving DecidableEq, Repr

def Server.res? (s : Server) (u : IRI) : Option Res := s.resources.find? (·.uri == u)

/-- Contained resources of `c`, in listing order. -/
def Server.children (s : Server) (c : IRI) : List IRI :=
  (s.members.filter (·.1 == c)).map (·.2)

/-- Parent container of `u` in the store. -/
def Server.parent? (s : Server) (u : IRI) : Option IRI :=
  (s.members.find? (·.2 == u)).map (·.1)

/-- 6.1 / 6.2 step "let `CONTAINED` be the set of contained resources sorted by type,
    containers first". Stable within each group. -/
def Server.containedSorted (s : Server) (c : IRI) : List IRI :=
  let cs := s.children c
  let isC (u : IRI) : Bool := match s.res? u with
    | some r => r.rtype == .container
    | none => false
  cs.filter isC ++ cs.filter (fun u => !isC u)

/-- The shape tree manager associated with resource `r`. -/
def Server.manager? (s : Server) (r : IRI) : Option Manager :=
  s.managers.find? (·.managed? == some r)

/-- All assignments on the server. -/
def Server.allAssignments (s : Server) : List Assignment := s.managers.flatMap (·.assignments)

def Server.findAssignment (s : Server) (id : IRI) : Option Assignment :=
  s.allAssignments.find? (·.id == id)

/-- Replace (or remove, for an empty list) the manager of `r`, kept at `muri`. -/
def Server.setAssignments (s : Server) (r muri : IRI) (as : List Assignment) : Server :=
  let others := s.managers.filter (·.managed? != some r)
  { s with managers := if as.isEmpty then others else others ++ [{ uri := muri, assignments := as }] }

/-- Parameters the document leaves to the platform. -/
structure Env where
  /-- 8 Definitions "Shape -- a schema definition allowing validation of an RDF subject":
      single-node conformance of a shape language (ShEx, SHACL), delegated. -/
  conforms : IRI → Graph → IRI → Bool
  /-- Dereferencing of shape-tree IRIs (documents hosting shape trees). -/
  trees : IRI → Option ShapeTree
  /-- Where the server keeps the manager of a resource (examples: `<resource>.shapetree`). -/
  managerUriOf : IRI → IRI
  /-- 5.2 server step "Let `R` be the primary resource directly associated with `MANAGER`". -/
  primaryOf : IRI → Option IRI
  /-- Resource name of a URI (6.4 "resource name of `R`"); URI parsing, delegated. -/
  nameOf : IRI → String
  /-- Parent container of a URI that is to be created by `PUT` (5.4 server "Let `PC` be the
      parent container for `TR`"); URI parsing, delegated. -/
  parentOf : IRI → Option IRI
  /-- URI a server mints for a `POST` into a container. -/
  mintChild : IRI → List Link → IRI
  /-- IRI of a new assignment in the manager at the given URI, given the existing ones. -/
  freshAssignmentId : IRI → List Assignment → IRI

/-- Hypotheses the document relies on. -/
structure Env.WF (e : Env) : Prop where
  primary_manager : ∀ r, e.primaryOf (e.managerUriOf r) = some r
  fresh : ∀ (m : IRI) (as : List Assignment), ¬ (as.any (·.id == e.freshAssignmentId m as) = true)

/-- Shape-tree lookup: the reserved trees of the vocabulary first, then `Env.trees`. -/
def Env.tree? (e : Env) (i : IRI) : Option ShapeTree :=
  match reservedTrees.find? (·.id == i) with
  | some t => some t
  | none => e.trees i

/-! ## Validation results (6.3, 6.4 Outputs) -/

/-- 6.3 / 6.4 output "A validation result containing: Valid (true or false); Validating shape
    tree `ST`; Matching shape tree in `ST st:contains` (6.3 only); Matching shape (if
    applicable); Matching focus node (if applicable)". -/
structure VResult where
  valid : Bool
  validating : IRI
  matching : Option IRI := none
  shape : Option IRI := none
  focus : Option IRI := none
  deriving DecidableEq, Repr

def VResult.fail (t : IRI) : VResult := { valid := false, validating := t }

/-- Candidate focus nodes: the IRI subjects of the graph. -/
def focusCandidates (g : Graph) : List IRI := (g.map (·.s)).eraseDups.filterMap Term.asIri?

/-- Shape validation of a body. With a focus node, that node must conform. Without one, 2:
    "`R` has at most one node which conforms to shape `SH`"; the unique conforming node is the
    matching focus node (none or several: failure). -/
def shapeFocus (e : Env) (sh : IRI) (g : Graph) (fn : Option IRI) : Option IRI :=
  match fn with
  | some f => if e.conforms sh g f then some f else none
  | none =>
    match (focusCandidates g).filter (e.conforms sh g) with
    | [f] => some f
    | _ => none

/-- 6.4 Validate Resource.
    1. "Return a failing validation result if `ST st:expectedType` is set and is not the resource
       type of `R`" (read as `st:expectsType`, the only such property; it is mandatory);
    2. "... if `ST rdfs:label` is set and is not equal to the resource name of `R`";
    3. "... if `ST st:shape` is set and shape validation of the body content of `R` fails";
    4. "Return a positive validation result". -/
def validateResource (e : Env) (t : ShapeTree) (r : Res) (fn : Option IRI) : VResult :=
  if t.expectsType != r.rtype then VResult.fail t.id
  else if (match t.label with | some l => l != r.name | none => false) then VResult.fail t.id
  else
    match t.shape with
    | none => { valid := true, validating := t.id }
    | some sh =>
      match shapeFocus e sh r.graph fn with
      | none => VResult.fail t.id
      | some f => { valid := true, validating := t.id, shape := some sh, focus := some f }

/-- Run 6.4 for each candidate in turn; the first positive result wins (the document does not
    say how the results of step 4 of 6.3 are combined). -/
def firstValid (e : Env) (sttId : IRI) (r : Res) (fn : Option IRI) : List IRI → VResult
  | [] => VResult.fail sttId
  | c :: cs =>
    match e.tree? c with
    | none => firstValid e sttId r fn cs
    | some ct =>
      let v := validateResource e ct r fn
      if v.valid then { v with validating := sttId, matching := some c }
      else firstValid e sttId r fn cs

/-- 6.3 Validate Contained Resource.
    1. "If `TST st:contains` is empty, return a true validation result" (read as `ST`; the
       literal `TST` is `validateContainedResourceLit`);
    2. "If `TST` is provided but does not exist in `ST st:contains` return a false validation
       result";
    3. "If `TST` is provided call Validate Resource with inputs: `TST`, `R`, `FN`";
    4. "If `TST` is not provided then for each shape tree `CST` linked via `ST st:contains`
       call Validate Resource with inputs: `CST`, `R`, `FN`". -/
def validateContainedResource (e : Env) (stt : ShapeTree) (r : Res) (tst fn : Option IRI) :
    VResult :=
  if stt.contains.isEmpty then { valid := true, validating := stt.id }
  else
    match tst with
    | some t =>
      if !stt.contains.contains t then VResult.fail stt.id
      else
        match e.tree? t with
        | none => VResult.fail stt.id
        | some tt =>
          let v := validateResource e tt r fn
          if v.valid then { v with validating := stt.id, matching := some t }
          else VResult.fail stt.id
    | none => firstValid e stt.id r fn stt.contains

/-- 6.3 with step 1 read literally ("`TST st:contains`"): with a target tree that contains
    nothing, the resource is accepted without steps 2 and 3. -/
def validateContainedResourceLit (e : Env) (stt : ShapeTree) (r : Res) (tst fn : Option IRI) :
    VResult :=
  match tst.bind e.tree? with
  | some tt =>
    if tt.contains.isEmpty then { valid := true, validating := stt.id, matching := tst }
    else validateContainedResource e { stt with contains := stt.contains } r tst fn
  | none => validateContainedResource e stt r tst fn

theorem validateResource_valid_type {e : Env} {t : ShapeTree} {r : Res} {fn : Option IRI}
    (h : (validateResource e t r fn).valid = true) : t.expectsType = r.rtype := by
  unfold validateResource at h
  by_cases h1 : t.expectsType = r.rtype
  · exact h1
  · simp [h1, VResult.fail] at h

theorem validateResource_valid_label {e : Env} {t : ShapeTree} {r : Res} {fn : Option IRI}
    {l : String} (hl : t.label = some l) (h : (validateResource e t r fn).valid = true) :
    l = r.name := by
  unfold validateResource at h
  by_cases h1 : t.expectsType = r.rtype
  · by_cases h2 : l = r.name
    · exact h2
    · simp [h1, hl, h2, VResult.fail] at h
  · simp [h1, VResult.fail] at h

theorem validateResource_valid_shape {e : Env} {t : ShapeTree} {r : Res} {fn : Option IRI}
    {sh : IRI} (hs : t.shape = some sh) (h : (validateResource e t r fn).valid = true) :
    ∃ f, (validateResource e t r fn).focus = some f ∧ e.conforms sh r.graph f = true := by
  unfold validateResource at h ⊢
  by_cases h1 : t.expectsType = r.rtype
  · by_cases h2 : (match t.label with | some l => l != r.name | none => false) = true
    · simp [h1, h2, VResult.fail] at h
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ite_false, h2, hs] at h ⊢
      revert h
      unfold shapeFocus
      cases fn with
      | some f =>
        by_cases hc : e.conforms sh r.graph f = true
        · simp [hc]
        · simp [hc, VResult.fail]
      | none =>
        generalize hfl : List.filter (e.conforms sh r.graph) (focusCandidates r.graph) = fl
        cases fl with
        | nil => simp [VResult.fail]
        | cons f rest =>
          cases rest with
          | nil =>
            have : f ∈ List.filter (e.conforms sh r.graph) (focusCandidates r.graph) := by
              rw [hfl]; simp
            rw [List.mem_filter] at this
            simp [this.2]
          | cons _ _ => simp [VResult.fail]
  · simp [h1, VResult.fail] at h

theorem firstValid_mem {e : Env} {sttId : IRI} {r : Res} {fn : Option IRI} :
    ∀ {cs : List IRI} {c : IRI}, (firstValid e sttId r fn cs).valid = true →
      (firstValid e sttId r fn cs).matching = some c → c ∈ cs := by
  intro cs
  induction cs with
  | nil => intro c h; simp [firstValid, VResult.fail] at h
  | cons x xs ih =>
    intro c hv hm
    unfold firstValid at hv hm
    cases ht : e.tree? x with
    | none =>
      simp only [ht] at hv hm
      exact List.mem_cons_of_mem _ (ih hv hm)
    | some ct =>
      simp only [ht] at hv hm
      by_cases hval : (validateResource e ct r fn).valid = true
      · simp [hval] at hm; simp [hm]
      · simp [hval] at hv hm; exact List.mem_cons_of_mem _ (ih hv hm)

/-- 6.3 output "Matching shape tree in `ST st:contains`": a positive result with a matching
    tree names a member of `ST st:contains`. -/
theorem validateContained_matching_mem {e : Env} {stt : ShapeTree} {r : Res}
    {tst fn : Option IRI} {c : IRI}
    (hv : (validateContainedResource e stt r tst fn).valid = true)
    (hm : (validateContainedResource e stt r tst fn).matching = some c) :
    c ∈ stt.contains := by
  unfold validateContainedResource at hv hm
  by_cases he : stt.contains.isEmpty = true
  · simp [he] at hm
  · simp only [he, Bool.false_eq_true, ite_false] at hv hm
    cases tst with
    | none => exact firstValid_mem hv hm
    | some t =>
      by_cases hc : stt.contains.contains t = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at hv hm
        cases ht : e.tree? t with
        | none => simp [ht, VResult.fail] at hv
        | some tt =>
          simp only [ht] at hv hm
          by_cases hval : (validateResource e tt r fn).valid = true
          · simp [hval] at hm; subst hm; simpa using hc
          · simp [hval, VResult.fail] at hv
      · have hc' : (!stt.contains.contains t) = true := by simpa using hc
        simp only [hc', ite_true, VResult.fail] at hv
        exact absurd hv (by decide)

/-! ## 6.1 Assign Shape Tree to Resource, 6.2 Unassign Shape Tree from Resource -/

/-- Why an algorithm stopped. -/
inductive Failure where
  | outOfFuel
  | noResource (u : IRI)
  | noTree (t : IRI)
  | invalid (u : IRI)
  | noParentAssignment (u : IRI)
  | noMatchingTree (u : IRI)
  deriving DecidableEq, Repr

/-- Readings of 6.1 where the text cannot be followed as written.
    * `recurseOnChild`: step "Call Assign Shape Tree to Resource with inputs: `RTMR`, `RTASN`,
      `RASN`, `R`, `NULL`" passes `R`; the repaired reading passes the contained resource `CR`.
    * `rootIsRtasn`: step "Let `st:hasRootAssignment` be `RASN`"; the repaired reading uses
      `RTASN` (3.2 "any subsequent assignment ... reference it via `st:hasRootAssignment`").
    * `rootFocusFromAssignment`: step "If `AVR` was not provided call Validate Resource with
      inputs: `RST`, `R`, `NULL`"; the repaired reading uses the focus node the client put in
      the root assignment (5.2 client "Let `ASN st:focusNode` be `FN`"). -/
structure Reading where
  recurseOnChild : Bool
  rootIsRtasn : Bool
  rootFocusFromAssignment : Bool
  deriving DecidableEq, Repr

def Reading.repaired : Reading := ⟨true, true, true⟩
def Reading.literal : Reading := ⟨false, false, false⟩

/-- The root shape tree assignment of a planted hierarchy, as 6.1 uses it (`RTASN`): its IRI,
    the resource it manages, the tree it assigns and its focus node. -/
structure RootRef where
  id : IRI
  manages : Option IRI
  assigns : IRI
  focusNode : Option IRI := none
  deriving DecidableEq, Repr

def RootRef.ofAssignment (a : Assignment) : RootRef :=
  { id := a.id, manages := some a.manages, assigns := a.assigns, focusNode := a.focusNode }

/-- 6.1 Assign Shape Tree to Resource, inputs `RTASN` (`rt`), `PASN` (`pasn`), `R` (`ru`), `AVR`
    (`avr`); `RTMR` is not used by any step and is omitted. Returns the new server state or the
    failure that stopped it (failure leaves nothing changed: the document does not say how a
    failed validation inside a plant is reported; atomic failure is a modelling choice).
    1. "Let `ATPLANTROOT` be true if `RTASN st:manages` is `R`";
    2. "If `AVR` is provided": `RST`, `RFN` from it;
    3. "If `ATPLANTROOT`": `RST` = `RTASN st:assigns`, validate if `AVR` was not provided;
    4. "If not `ATPLANTROOT` and `AVR` was not provided": Validate Contained Resource with
       `PASN st:assigns`, `R` (and `NULL`, `NULL`: `RST`, `RFN` are not yet set);
    5. "Let `RMR` be the shape tree manager associated with `R`";
    6. "Let `RASN` be a new shape tree assignment created for `R`" (at the plant root the client's
       assignment `RTASN` itself);
    7-8. contained resources, containers first, each assigned with `PASN` = `RASN`;
    9. "Create or Update the Shape Tree Manager `RMR`".
    Fuel bounds the depth of the containment hierarchy. A contained resource whose parent tree
    has an empty `st:contains` is left unmanaged (6.3 step 1 gives no matching tree). -/
def assignResource (e : Env) (rd : Reading) (rt : RootRef) : Nat → Option Assignment → IRI →
    Option VResult → Server → Except Failure Server
  | 0, _, _, _, _ => .error .outOfFuel
  | fuel + 1, pasn, ru, avr, s =>
    match s.res? ru with
    | none => .error (.noResource ru)
    | some r =>
      let atRoot := rt.manages == some ru
      let chosen : Except Failure (IRI × Option IRI) :=
        if atRoot then
          match avr with
          | some v => .ok (rt.assigns, v.focus)
          | none =>
            match e.tree? rt.assigns with
            | none => .error (.noTree rt.assigns)
            | some t =>
              let v := validateResource e t r
                (if rd.rootFocusFromAssignment then rt.focusNode else none)
              if v.valid then .ok (rt.assigns, v.focus) else .error (.invalid ru)
        else
          match avr with
          | some v =>
            match v.matching with
            | some m => .ok (m, v.focus)
            | none => .error (.noMatchingTree ru)
          | none =>
            match pasn with
            | none => .error (.noParentAssignment ru)
            | some p =>
              match e.tree? p.assigns with
              | none => .error (.noTree p.assigns)
              | some pt =>
                let v := validateContainedResource e pt r none none
                if !v.valid then .error (.invalid ru)
                else match v.matching with
                  | some m => .ok (m, v.focus)
                  | none => .error (.noMatchingTree ru)
      match chosen with
      | .error f => .error f
      | .ok (rst, rfn) =>
        match e.tree? rst with
        | none => .error (.noTree rst)
        | some rstT =>
          let muri := e.managerUriOf ru
          let existing := match s.manager? ru with
            | some m => m.assignments
            | none => []
          let rid := if atRoot then rt.id else e.freshAssignmentId muri existing
          let rasn : Assignment :=
            { id := rid, assigns := rst, manages := ru,
              hasRootAssignment := if rd.rootIsRtasn then rt.id else rid,
              focusNode := rfn, shape := rstT.shape }
          let kids := if rstT.contains.isEmpty then [] else s.containedSorted ru
          let step (acc : Except Failure Server) (cr : IRI) : Except Failure Server :=
            match acc with
            | .error f => .error f
            | .ok s' =>
              assignResource e rd rt fuel (some rasn) (if rd.recurseOnChild then cr else ru)
                none s'
          match kids.foldl step (.ok s) with
          | .error f => .error f
          | .ok s' =>
            let ex' := match s'.manager? ru with
              | some m => m.assignments.filter (·.id != rid)
              | none => []
            .ok (s'.setAssignments ru muri (ex' ++ [rasn]))

/-- 6.2 Unassign Shape Tree from Resource, inputs `RTASN` (its IRI `rtId`) and `R`.
    1. "Let `RMR` be the shape tree manager associated with `R`";
    2. "Let `RASN` be the shape tree assignment to remove for `R` where `RTASN` is equivalent to
       `RASN st:hasRootAssignment`" (none: `R` is outside this hierarchy and is left alone);
    3. "Let `RASNST` be the shape tree `RASN st:assigns`" (not used further by the text);
    4-5. contained resources, containers first, unassigned with the same `RTASN`;
    6. "Update or delete the Shape Tree Manager `RMR`" (deleted when no assignment remains). -/
def unassignResource (e : Env) (rtId : IRI) : Nat → IRI → Server → Except Failure Server
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, ru, s =>
    match s.manager? ru with
    | none => .ok s
    | some rmr =>
      match rmr.assignments.find? (·.hasRootAssignment == rtId) with
      | none => .ok s
      | some rasn =>
        let step (acc : Except Failure Server) (cr : IRI) : Except Failure Server :=
          match acc with
          | .error f => .error f
          | .ok s' => unassignResource e rtId fuel cr s'
        match (s.containedSorted ru).foldl step (.ok s) with
        | .error f => .error f
        | .ok s' =>
          let rest := match s'.manager? ru with
            | some m => m.assignments.filter (· != rasn)
            | none => []
          .ok (s'.setAssignments ru (e.managerUriOf ru) rest)

/-- Default fuel: one more than the number of resources (enough for any acyclic hierarchy). -/
def Server.fuel (s : Server) : Nat := s.resources.length + 1

end Owl2Verify.SemWeb.Full.ShapeTrees
