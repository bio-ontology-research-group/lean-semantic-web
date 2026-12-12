import Owl2Verify.SemWeb.Full.ShapeTrees.Runs
/-!
  Owl2Verify.SemWeb.Full.ShapeTrees.Virtual

  Section 2, virtual hierarchies: "A virtual hierarchy is defined by shape tree references that
  link to other shape trees by the `st:references` property", with `st:viaShapePath` (a shape
  path, "a string that defines a traversal of a shape schema", ShExPath, delegated) or
  `st:viaPredicate`; and the figure "Shape tree validation of a virtual hierarchy".

  The document gives no algorithm for references (no operation of section 5 or 6 uses them).
  `virtualAssign` is the reading used here: from a resource and its tree, follow every
  reference from the resource's focus node and associate the referenced tree with each
  resource reached.
-/

namespace Owl2Verify.SemWeb.Full.ShapeTrees

/-- Parameters of virtual hierarchies: ShExPath evaluation (delegated to the ShExPath draft) and
    the resource that holds a node (fragment removal; URI parsing). -/
structure PathEnv where
  evalShapePath : String → Graph → IRI → List Term
  docOf : IRI → IRI

/-- 2: "An { `STR` `st:viaShapePath` `PATH` } triple identifies the shape path through which a
    managed instance of `ST3` can be found via the instance data of `STI`"; "An { `STR`
    `st:viaPredicate` `PRED` } triple identifies the RDF predicate through which ...". The
    resources reached from focus node `f` of graph `g`. -/
def reached (pe : PathEnv) (g : Graph) (f : IRI) (ref : Reference) : List IRI :=
  let nodes := match ref.via with
    | .predicate p => objects g (.iri f) p
    | .shapePath sp => pe.evalShapePath sp g f
  (nodes.filterMap Term.asIri?).map pe.docOf

/-- 2: "An { `ST` `st:references` `STR` } triple indicates that the shape tree identified in
    shape tree reference `STR`, is referenced through the instance data of `STI`": the
    resource/tree pairs of the virtual hierarchy below `u` with tree `t` (fuel bounds the
    depth). References are followed from the node that conforms to the tree's shape, whether or
    not the resource passes the rest of Validate Resource (conformance is `virtualValidity`). -/
def virtualAssign (e : Env) (pe : PathEnv) (s : Server) : Nat → IRI → IRI → List (IRI × IRI)
  | 0, _, _ => []
  | fuel + 1, u, t =>
    match s.res? u, e.tree? t with
    | some r, some tt =>
      (u, t) ::
        (match tt.shape.bind (fun sh => shapeFocus e sh r.graph none) with
         | none => []
         | some f => tt.references.flatMap fun ref =>
             (reached pe r.graph f ref).flatMap fun d =>
               virtualAssign e pe s fuel d ref.referencesShapeTree)
    | _, _ => []

/-- Each pair of the virtual hierarchy, with the result of Validate Resource (6.4). -/
def virtualValidity (e : Env) (pe : PathEnv) (s : Server) (fuel : Nat) (u t : IRI) :
    List (IRI × Bool) :=
  (virtualAssign e pe s fuel u t).map fun (x, y) =>
    (x, match s.res? x, e.tree? y with
        | some r, some tt => (validateResource e tt r none).valid
        | _, _ => false)

/-- A virtual hierarchy is satisfied when every resource reached conforms to its tree. -/
def virtualConsistent (e : Env) (pe : PathEnv) (s : Server) (fuel : Nat) (u t : IRI) : Bool :=
  (virtualValidity e pe s fuel u t).all (·.2)

theorem virtualAssign_head (e : Env) (pe : PathEnv) (s : Server) (fuel : Nat) (u t : IRI)
    (r : Res) (tt : ShapeTree) (hr : s.res? u = some r) (ht : e.tree? t = some tt) :
    (virtualAssign e pe s (fuel + 1) u t).head? = some (u, t) := by
  simp [virtualAssign, hr, ht]

namespace Virtual

open Owl2Verify.SemWeb.Full.ShapeTrees.Examples
open Owl2Verify.SemWeb.Full.ShapeTrees.Runs

def V (n : String) : IRI := H ++ n
def vNodes : List String :=
  ["project-1", "milestone-A", "task-43", "task-48", "attachment-aa89", "task-61", "issue-22",
   "attachment-cd12", "attachment-ef55", "issue-31"]

/-- A resource typed `ex:<cls>` with extra links from `<u#it>`. -/
def vres (n cls : String) (links : List (String × String)) : Res :=
  { uri := V n, name := n, rtype := .resource,
    body := .rdf (T (I (V n ++ "#it")) rdfType (I (exc ++ cls)) ::
      links.map (fun (p, o) => T (I (V n ++ "#it")) (exc ++ p) (I o))) }

/-- The figure's virtual hierarchy: flat, non-container resources (the figure writes them
    without a trailing slash), linked through their data. -/
def vstore : Server :=
  { resources :=
      [ vres "project-1" "Project" [("hasMilestone", V "milestone-A#it")],
        vres "milestone-A" "Milestone"
          [("hasTask", V "task-43#it"), ("hasTask", V "task-48#it"), ("hasTask", V "task-61#it"),
           ("hasIssue", V "issue-22#it"), ("hasIssue", V "issue-31#it")],
        vres "task-43" "Task" [],
        vres "task-48" "Task" [("hasAttachment", V "attachment-aa89")],
        bin (V "attachment-aa89") "attachment-aa89",
        vres "task-61" "Task" [],
        vres "issue-22" "Issue"
          [("hasAttachment", V "attachment-cd12"), ("hasAttachment", V "attachment-ef55")],
        bin (V "attachment-cd12") "attachment-cd12",
        bin (V "attachment-ef55") "attachment-ef55",
        vres "issue-31" "Issue" [] ] }

/-- Stand-in ShExPath: the three paths of the snippet, each read as its final predicate. -/
def vpe : PathEnv :=
  { evalShapePath := fun sp g f =>
      match [("@ex:ProjectShape~ex:hasMilestone", "hasMilestone"),
             ("@ex:TaskShape~ex:hasAttachment", "hasAttachment"),
             ("@ex:IssueShape~ex:hasAttachment", "hasAttachment")].lookup sp with
      | some p => objects g (.iri f) (exc ++ p)
      | none => []
    docOf := fun i => (vNodes.map V).find? (fun u => i == u ++ "#it" || i == u) |>.getD i }

/-- The figure's table: managed resource and associated shape tree. -/
def virtualTable : List (IRI × IRI) :=
  [ (V "project-1", vProjectTreeIri), (V "milestone-A", vMilestoneTreeIri),
    (V "task-43", vTaskTreeIri), (V "task-48", vTaskTreeIri),
    (V "attachment-aa89", st .NonRDFResourceTree), (V "task-61", vTaskTreeIri),
    (V "issue-22", vIssueTreeIri), (V "attachment-cd12", st .NonRDFResourceTree),
    (V "attachment-ef55", st .NonRDFResourceTree), (V "issue-31", vIssueTreeIri) ]

def vResult : List (IRI × IRI) := virtualAssign physEnv vpe vstore 6 (V "project-1") vProjectTreeIri

/-- Following the references from `/project-1` with `<#VirtualProjectTree>` reaches exactly the
    resources of the figure, each with the tree the figure lists. -/
theorem virtual_matches_figure :
    vResult.all (fun p => virtualTable.contains p) = true ∧
    virtualTable.all (fun p => vResult.contains p) = true ∧ vResult.length = 10 := by
  decide +kernel

/-- Observation: `<#VirtualIssueTree>` has `st:expectsType st:Container` while the rest of the
    virtual example uses `st:Resource`; with the issues as plain resources (as the figure's
    names suggest) exactly the two issues fail Validate Resource. -/
theorem virtual_issue_type :
    (virtualValidity physEnv vpe vstore 6 (V "project-1") vProjectTreeIri).filter (!·.2) =
      [(V "issue-22", false), (V "issue-31", false)] := by decide +kernel

end Virtual

end Owl2Verify.SemWeb.Full.ShapeTrees
