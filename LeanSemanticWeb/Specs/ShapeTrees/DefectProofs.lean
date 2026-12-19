/-
Defect statements for Shape Trees (batch d2), over the transcribed algorithms of
`Algorithms`, `Operations`, `Runs`, `Examples`, `Base` and `Tree`.
-/
import LeanSemanticWeb.Specs.ShapeTrees.Runs

namespace LeanSemanticWeb.Specs.ShapeTrees.DefectProofs
open LeanSemanticWeb.Specs.ShapeTrees LeanSemanticWeb.Specs.ShapeTrees.Examples
  LeanSemanticWeb.Specs.ShapeTrees.Runs

/-! ## SHAPE-TREES-O14: Unplant does not check that the assignment is a root -/

/-- 5.2/5.3 server steps 1-8 exactly as numbered, without the sentence of the 5.3 description
("This operation will fail immediately if the shape tree to unplant is not the root shape tree
assignment"), which no step performs. -/
def managerUpdateSteps (e : Env) (rd : Reading) (s : Server) (muri : IRI)
    (umr : List Assignment) : Outcome :=
  match e.primaryOf muri with
  | none => (s, { status := .notFound })
  | some r =>
    let emr := match s.manager? r with
      | some m => m.assignments
      | none => []
    let added := umr.filter (fun a => !(emr.any (·.id == a.id)))
    let removed := emr.filter (fun a => !(umr.any (·.id == a.id)))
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

/-- Whether the client side of Unplant produced a request (rather than a failure). -/
def clientOk : Except ClientFailure Request → Bool
  | .ok _ => true
  | .error _ => false

/-- SHAPE-TREES-O14, 5.3: on the planted hierarchy, unplanting the (non-root) milestone tree
from `milestone-A/`: the client steps raise no failure, the server steps as numbered answer
204 but change nothing (6.2 finds assignments by their root, so the assignment stays), while
the sentence of the description demands failure (the transcription's check answers rejected). -/
theorem shape_trees_o14_unplant_non_root :
    clientOk (unplantClient (planted.net physEnv .repaired) M milestoneTreeIri) = true ∧
    (managerUpdateSteps physEnv .repaired planted (M ++ ".shapetree") []).2.status = .noContent ∧
    treesOf (managerUpdateSteps physEnv .repaired planted (M ++ ".shapetree") []).1 M
      = [milestoneTreeIri] ∧
    (managerUpdate physEnv .repaired planted (M ++ ".shapetree") []).2.status = .rejected := by
  decide +kernel

/-! ## SHAPE-TREES-O19 and O21: examples and algorithm against the 3.3 schema -/

/-- SHAPE-TREES-O19, 3.3 vs the 3.2 examples: `<#AssignmentShape>` requires `a st:Assignment`,
the document's manager examples carry no type, so they fail `<#ManagerShape>`; typed, they pass. -/
theorem shape_trees_o19_examples_fail_schema :
    conformsManager managerMultipleGraph (I projectsMgr) = false ∧
    conformsManager managerSingleGraph (I task48Mgr) = false ∧
    conformsManager managerMultiple.toGraph (I projectsMgr) = true ∧
    conformsManager managerSingle.toGraph (I task48Mgr) = true := by decide +kernel

/-- The manager the 5.2 client sends, as a graph. -/
def plantBody (tst : IRI) (fn : Option IRI) : Option Graph :=
  match plantClient physEnv (store0.net physEnv .repaired) P tst fn with
  | .ok { body := .rdf g, .. } => some g
  | _ => none

/-- SHAPE-TREES-O21, 5.2 client vs 3.3 schema: planting a shape tree that has an `st:shape`
without the optional `FN` makes the client send an assignment with `st:shape` and no
`st:focusNode`, which `( st:focusNode IRI ; st:shape IRI ) ?` of `<#AssignmentShape>` rejects;
with `FN` the same request conforms. -/
theorem shape_trees_o21_plant_without_focus_node :
    (plantBody projectTreeIri none).map (fun g => conformsManager g (I (P ++ ".shapetree")))
      = some false ∧
    (plantBody projectTreeIri (some (P ++ "#it"))).map
      (fun g => conformsManager g (I (P ++ ".shapetree"))) = some true := by decide +kernel

/-! ## SHAPE-TREES-O27: vocabulary file slips -/

/-- SHAPE-TREES-O27, shapetrees.ttl: (1) `st:usesLanguage` has a domain that is no declared
class; (2) `st:manages` has domain `st:Manager` and `st:shape` domain `st:ShapeTree`, but in
the document's own manager example every subject of these properties is an `st:Assignment` and
neither a `st:Manager` nor a `st:ShapeTree`; (3) `st:referencesShapeTree` and `st:viaPredicate`
are datatype properties although their values in `project-tree.ttl` are IRIs; (4) the Link
relations of 5.4 are undeclared. -/
theorem shape_trees_o27_vocabulary_slips :
    ((vocabularyFile.find? (·.term == .usesLanguage)).bind (·.domain)).any
      (fun c => !declaredClassIris.contains c) = true ∧
    ((vocabularyFile.find? (·.term == .manages)).bind (·.domain) = some (st .Manager)) ∧
    ((vocabularyFile.find? (·.term == .shape)).bind (·.domain) = some (st .ShapeTree)) ∧
    (managerSingle.toGraph.filter (fun t => t.p == st .manages || t.p == st .shape)).all
      (fun t => managerSingle.toGraph.contains ⟨t.s, rdfType, .iri (st .Assignment)⟩ &&
        !managerSingle.toGraph.contains ⟨t.s, rdfType, .iri (st .Manager)⟩ &&
        !managerSingle.toGraph.contains ⟨t.s, rdfType, .iri (st .ShapeTree)⟩) = true ∧
    ((vocabularyFile.filter (·.kind == .datatypeProperty)).map (·.term) =
      [.referencesShapeTree, .viaShapePath, .viaPredicate]) ∧
    (projectTreeGraph.filter (fun t => t.p == st .referencesShapeTree || t.p == st .viaPredicate)).all
      (fun t => t.o.isIri) = true ∧
    declared .TargetShapeTree = false ∧ declared .FocusNode = false := by decide +kernel

/-! ## SHAPE-TREES-X1, X2, X3: algorithm 6.1 and 6.3 as written -/

/-- SHAPE-TREES-X1, 6.1 "Let `st:hasRootAssignment` be `RASN`": with this step every assignment
of the planted hierarchy is its own root (ten roots, where 3.2 and the 5.1 example have one),
and the later Unplant leaves nine managers behind. -/
theorem shape_trees_x1_every_assignment_is_root :
    statusOf (plantRun selfRoot) = some .noContent ∧
    plantedSelfRoot.allAssignments.all Assignment.isRoot = true ∧
    (planted.allAssignments.filter Assignment.isRoot).length = 1 ∧
    (stateOf (runUnplant physEnv selfRoot plantedSelfRoot P projectTreeIri)).managers.length = 9 := by
  decide +kernel

/-- SHAPE-TREES-X2, 6.1 last loop "Call Assign Shape Tree to Resource with inputs: `RTMR`,
`RTASN`, `RASN`, `R`, `NULL`": passing `R` instead of `CR` makes the recursion revisit `R`, it
runs out of fuel for every fuel tried and the plant is rejected; passing `CR` succeeds. -/
theorem shape_trees_x2_recursion_on_R :
    assignResource physEnv .literal (RootRef.ofAssignment rootAsn) 12 (some rootAsn) P none
      store0 = .error .outOfFuel ∧
    assignResource physEnv .literal (RootRef.ofAssignment rootAsn) 40 (some rootAsn) P none
      store0 = .error .outOfFuel ∧
    statusOf (plantRun .literal) = some .rejected ∧
    statusOf (plantRun .repaired) = some .noContent := by decide +kernel

/-- SHAPE-TREES-X3, 6.3 step 1 "If `TST st:contains` is empty, return a true validation result":
with `TST` the (optional) target tree, a binary posted with target tree
`st:NonRDFResourceTree` (which contains nothing) is accepted into the milestone container,
although the milestone tree does not contain that tree; with `ST` it is rejected. -/
theorem shape_trees_x3_target_tree_contains :
    (validateContainedResourceLit physEnv milestoneTree (bin T99 "x")
      (some (st .NonRDFResourceTree)) none).valid = true ∧
    (validateContainedResource physEnv milestoneTree (bin T99 "x")
      (some (st .NonRDFResourceTree)) none).valid = false := by decide +kernel

end LeanSemanticWeb.Specs.ShapeTrees.DefectProofs
