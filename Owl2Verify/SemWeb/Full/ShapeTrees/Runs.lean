import Owl2Verify.SemWeb.Full.ShapeTrees.Examples
/-!
  Owl2Verify.SemWeb.Full.ShapeTrees.Runs

  Complete runs of the operations against the reference server, on the physical hierarchy of
  the figure "Shape tree validation of a physical hierarchy" (section 2) and the trees of
  `project-tree.ttl`:

  * Plant `<#ProjectTree>` on an existing, filled `/project-1/` (5.2, 6.1 depth-first): every
    resource gets the tree the figure lists, the result is shape-tree consistent;
  * Create (5.4) accepted, rejected, passed through; Update (5.5) accepted and rejected; Delete
    (5.6) removes the manager; Unplant (5.3, 6.2) removes every assignment;
  * the literal readings of 6.1 and 6.3 and what they do on the same data.

  The shape language is a stand-in (a node conforms to `ex:XShape` when typed `ex:X`); the
  figure's resources get bodies that type one node each.
-/

namespace Owl2Verify.SemWeb.Full.ShapeTrees.Runs

open Owl2Verify.SemWeb.Full.ShapeTrees
open Owl2Verify.SemWeb.Full.ShapeTrees.Examples

def H : String := "https://storage.example/"
def P : IRI := H ++ "project-1/"
def M : IRI := P ++ "milestone-A/"
def T43 : IRI := M ++ "task-43/"
def T48 : IRI := M ++ "task-48/"
def A89 : IRI := T48 ++ "attachment-aa89"
def T61 : IRI := M ++ "task-61/"
def I22 : IRI := M ++ "issue-22/"
def C12 : IRI := I22 ++ "attachment-cd12"
def E55 : IRI := I22 ++ "attachment-ef55"
def I31 : IRI := M ++ "issue-31/"
def T99 : IRI := M ++ "task-99/"

/-- A body typing one node `<u#it>` with class `ex:<cls>`. -/
def typed (u cls : String) : Body := .rdf [T (I (u ++ "#it")) rdfType (I (exc ++ cls))]

def cont (u name cls : String) : Res := { uri := u, name := name, rtype := .container, body := typed u cls }
def bin (u name : String) : Res := { uri := u, name := name, rtype := .nonRDF, body := .binary }

/-- The figure's hierarchy below an unmanaged root container `/`, nothing planted. -/
def store0 : Server :=
  { resources :=
      [ { uri := H, name := "", rtype := .container },
        cont P "project-1" "Project", cont M "milestone-A" "Milestone",
        cont T43 "task-43" "Task", cont T48 "task-48" "Task", bin A89 "attachment-aa89",
        cont T61 "task-61" "Task", cont I22 "issue-22" "Issue", bin C12 "attachment-cd12",
        bin E55 "attachment-ef55", cont I31 "issue-31" "Issue" ],
    members := [ (H, P), (P, M), (M, T43), (M, T48), (T48, A89), (M, T61), (M, I22), (I22, C12),
                 (I22, E55), (M, I31) ] }

def allUris : List IRI := [H, P, M, T43, T48, A89, T61, I22, C12, E55, I31, T99]

/-- Stand-in shape language: `ex:XShape` is satisfied by a node typed `ex:X`. -/
def shapeClass (sh : IRI) : Option IRI :=
  [("ProjectShape", "Project"), ("MilestoneShape", "Milestone"), ("TaskShape", "Task"),
   ("IssueShape", "Issue")].findSome? (fun (s, c) => if sh == exc ++ s then some (exc ++ c) else none)

def physEnv : Env :=
  { conforms := fun sh g f => match shapeClass sh with
      | some c => g.contains (T (I f) rdfType (I c))
      | none => false
    trees := fun i => exTrees.find? (·.id == i)
    managerUriOf := fun u => u ++ ".shapetree"
    primaryOf := fun m => allUris.find? (fun u => u ++ ".shapetree" == m)
    nameOf := fun u => if u == T99 then "task-99" else ""
    parentOf := fun _ => none
    mintChild := fun c _ => if c == M then T99 else c ++ "new"
    freshAssignmentId := fun m as =>
      m ++ (["#a1", "#a2", "#a3", "#a4"].getD as.length "#aN") }

/-- The trees of a resource after a run. -/
def treesOf (s : Server) (u : IRI) : List IRI :=
  match s.manager? u with
  | some m => m.assignments.map (·.assigns)
  | none => []

/-- The figure's table: managed resource and associated shape tree. -/
def physTable : List (IRI × IRI) :=
  [ (P, projectTreeIri), (M, milestoneTreeIri), (T43, taskTreeIri), (T48, taskTreeIri),
    (A89, st .NonRDFResourceTree), (T61, taskTreeIri), (I22, issueTreeIri),
    (C12, st .NonRDFResourceTree), (E55, st .NonRDFResourceTree), (I31, issueTreeIri) ]

def stateOf : Except ClientFailure Outcome → Server
  | .ok (s, _) => s
  | .error _ => { resources := [] }

def statusOf : Except ClientFailure Outcome → Option Status
  | .ok (_, r) => some r.status
  | .error _ => none

/-- 5.2: plant `<#ProjectTree>` on `/project-1/` with focus node `<#it>`. -/
def plantRun (rd : Reading) : Except ClientFailure Outcome :=
  runPlant physEnv rd store0 P projectTreeIri (some (P ++ "#it"))

def planted : Server := stateOf (plantRun .repaired)

theorem plant_succeeds : statusOf (plantRun .repaired) = some .noContent := by decide +kernel

/-- After planting, every resource has exactly the shape tree the figure lists, and the root
    `/` stays unmanaged. -/
theorem plant_matches_figure :
    physTable.all (fun (u, t) => treesOf planted u == [t]) = true ∧ treesOf planted H = [] := by
  decide +kernel

/-- Every assignment of the planted hierarchy names the root assignment at `/project-1/`
    (3.2 `st:hasRootAssignment`), as the navigation table does for its hierarchy. -/
theorem plant_roots :
    planted.allAssignments.all (·.hasRootAssignment == P ++ ".shapetree#a1") = true ∧
    planted.allAssignments.length = 10 := by decide +kernel

/-- The planted state is shape-tree consistent. -/
theorem plant_consistent : consistent physEnv planted = true := by decide +kernel

/-- 3.1 on the planted state: the reference server advertises both links. -/
theorem planted_links :
    AdvertisesManagedBy (planted.net physEnv .repaired) (physTable.map (·.1)) physEnv.managerUriOf ∧
    AdvertisesManages (planted.net physEnv .repaired) (physTable.map (·.1)) physEnv.managerUriOf := by
  constructor
  · apply handle_advertises_managedBy
    · decide +kernel
    · decide +kernel
  · apply handle_advertises_manages
    · decide +kernel
    · decide +kernel

/-- 5.1 on the planted state: discovering `task-48/` returns its manager. -/
theorem planted_discover :
    (match (discover (planted.net physEnv .repaired) true T48).1 with
     | .managed m => m.assignments.map (·.assigns)
     | _ => []) = [taskTreeIri] := by decide +kernel

/-! ## 5.4 Create -/

def postTask (tst : Option IRI) (cls : String) : Request :=
  createClient .post M tst (some (T99 ++ "#it")) (typed T99 cls)
    [{ target := ldpBasicContainer, rel := "type" }]

/-- A task posted into the milestone with target tree `<#TaskTree>` is created and assigned. -/
theorem create_task :
    (handle physEnv .repaired planted (postTask (some taskTreeIri) "Task")).2.status = .created ∧
    treesOf (handle physEnv .repaired planted (postTask (some taskTreeIri) "Task")).1 T99 =
      [taskTreeIri] ∧
    consistent physEnv (handle physEnv .repaired planted (postTask (some taskTreeIri) "Task")).1
      = true := by decide +kernel

/-- Without a target tree the server finds the matching tree itself (6.3 step 4). -/
theorem create_task_untargeted :
    treesOf (handle physEnv .repaired planted (postTask none "Task")).1 T99 = [taskTreeIri] := by
  decide +kernel

/-- A task body with target `<#IssueTree>` is rejected and nothing changes. -/
theorem create_rejected :
    handle physEnv .repaired planted (postTask (some issueTreeIri) "Task") =
    (planted, { status := .rejected }) := by decide +kernel

/-- A binary posted into the milestone (which contains only task and issue trees) is
    rejected. -/
theorem create_binary_rejected :
    (handle physEnv .repaired planted
      (createClient .post M none none .binary)).2.status = .rejected := by decide +kernel

/-- 5.4 step 5: into the unmanaged root `/` the request passes through, no manager. -/
theorem create_passthrough :
    (handle physEnv .repaired planted (createClient .post H none none (typed (H ++ "new") "Task"))).2.status
      = .created ∧
    treesOf (handle physEnv .repaired planted
      (createClient .post H none none (typed (H ++ "new") "Task"))).1 (H ++ "new") = [] := by
  decide +kernel

/-- 6.3 step 1 read literally ("`TST st:contains` is empty"): a binary with target tree
    `st:NonRDFResourceTree` (which contains nothing) is accepted by the milestone, although the
    milestone tree does not contain that tree; the reading `ST` rejects it. -/
theorem validateContained_literal_differs :
    (validateContainedResourceLit physEnv milestoneTree (bin T99 "x")
      (some (st .NonRDFResourceTree)) none).valid = true ∧
    (validateContainedResource physEnv milestoneTree (bin T99 "x")
      (some (st .NonRDFResourceTree)) none).valid = false := by decide +kernel

/-! ## 5.5 Update, 5.6 Delete -/

theorem update_accepted :
    (handle physEnv .repaired planted (updateClient T43 (typed T43 "Task"))).2.status = .noContent :=
  by decide +kernel

/-- An update whose body no longer satisfies `ex:TaskShape` is rejected. -/
theorem update_rejected :
    handle physEnv .repaired planted (updateClient T43 (typed T43 "Issue")) =
    (planted, { status := .rejected }) := by decide +kernel

theorem delete_removes_manager :
    treesOf (handle physEnv .repaired planted (deleteClient A89)).1 A89 = [] ∧
    treesOf planted A89 = [st .NonRDFResourceTree] := by decide +kernel

/-! ## 5.3 Unplant -/

/-- Unplanting `<#ProjectTree>` from `/project-1/` removes every manager of the hierarchy. -/
theorem unplant_all :
    statusOf (runUnplant physEnv .repaired planted P projectTreeIri) = some .noContent ∧
    (stateOf (runUnplant physEnv .repaired planted P projectTreeIri)).managers = [] := by
  decide +kernel

/-! ## Literal readings of 6.1 -/

/-- The root assignment the client sends in `plantRun`. -/
def rootAsn : Assignment :=
  { id := P ++ ".shapetree#a1", assigns := projectTreeIri, manages := P,
    hasRootAssignment := P ++ ".shapetree#a1", focusNode := some (P ++ "#it"),
    shape := some (exc ++ "ProjectShape") }

/-- 6.1 as written recurses on `R` instead of `CR`: for a non-empty container the recursion
    never reaches the contained resources and runs out of any fuel given here. -/
theorem assign_literal_diverges :
    (assignResource physEnv .literal (RootRef.ofAssignment rootAsn) 12 (some rootAsn) P none
      store0) = .error .outOfFuel ∧
    (assignResource physEnv .literal (RootRef.ofAssignment rootAsn) 40 (some rootAsn) P none
      store0) = .error .outOfFuel := by decide +kernel

/-- The same plant under the literal reading is rejected (the server reports failure). -/
theorem plant_literal_rejected : statusOf (plantRun .literal) = some .rejected := by
  decide +kernel

/-- Recursion repaired but "Let `st:hasRootAssignment` be `RASN`" kept: every assignment is its
    own root. -/
def selfRoot : Reading := ⟨true, false, true⟩

def plantedSelfRoot : Server := stateOf (plantRun selfRoot)

/-- The plant succeeds and assigns the same trees, but the navigation information is lost: the
    state is not consistent (members are not in their parent's hierarchy), and the later
    Unplant (6.2 looks for `RTASN` in `st:hasRootAssignment`) leaves the nine descendants
    managed. -/
theorem selfRoot_breaks_unplant :
    statusOf (plantRun selfRoot) = some .noContent ∧
    physTable.all (fun (u, t) => treesOf plantedSelfRoot u == [t]) = true ∧
    consistent physEnv plantedSelfRoot = false ∧
    (stateOf (runUnplant physEnv selfRoot plantedSelfRoot P projectTreeIri)).managers.length = 9 := by
  decide +kernel

end Owl2Verify.SemWeb.Full.ShapeTrees.Runs
