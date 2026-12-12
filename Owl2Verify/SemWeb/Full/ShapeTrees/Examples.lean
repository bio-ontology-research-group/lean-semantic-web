import Owl2Verify.SemWeb.Full.ShapeTrees.Operations
/-!
  Owl2Verify.SemWeb.Full.ShapeTrees.Examples

  The document's own examples, transcribed by hand from the saved files (Turtle is not parsed
  here; RDF syntaxes are delegated):

  * `snippets/project-tree.ttl` (figures "Shape tree validation of a physical hierarchy" and "...
    of a virtual hierarchy"), checked against `<#ShapeTreeShape>` and read into the abstract
    syntax;
  * `snippets/manager-multiple.ttl` and `snippets/manager-single.ttl` (3.2 figures), the
    "Navigating a physical shape tree hierarchy" table, and the 5.1 / 5.2 / 5.3 HTTP examples;
  * the vocabulary-file integrity checks.

  Expected values come from the document's text and figures.
-/

namespace Owl2Verify.SemWeb.Full.ShapeTrees.Examples

open Owl2Verify.SemWeb.Full.ShapeTrees

/-! ## Vocabulary file -/

/-- `st:usesLanguage` has domain `st:ShapeTreeDecoratorIndex`, which the vocabulary does not
    declare (Observation). -/
theorem vocab_undeclared_domain : domainsRangesDeclared = false := by decide +kernel

/-- `st:expectsType` has range `owl:oneOf ( st:Container st:Resource )`, yet the vocabulary's own
    `st:NonRDFResourceTree` has `st:expectsType st:NonRDFResource`, and section 2 allows three
    values (Observation). -/
theorem vocab_expectsType_range : reservedTreesRespectRange = false := by decide +kernel

/-- The `Link` relations of 5.4 are not in the vocabulary file (Observation). -/
theorem vocab_link_relations_missing :
    declared .TargetShapeTree = false ∧ declared .FocusNode = false ∧ declared .managedBy = true :=
  by decide +kernel

/-! ## `project-tree.ttl` -/

/-- Base chosen for the snippet (the document does not say where it is served). -/
def B : String := "https://trees.example/project-tree.ttl"
/-- The snippet's `ex:` prefix (`http://www.example.com/ns/ex#`). -/
def exc : String := "http://www.example.com/ns/ex#"

def I (s : String) : Term := .iri s
def S (s : String) : Term := .lit s xsdString none
def T (s : Term) (p : IRI) (o : Term) : Triple := ⟨s, p, o⟩

def projectTreeIri : IRI := B ++ "#ProjectTree"
def milestoneTreeIri : IRI := B ++ "#MilestoneTree"
def taskTreeIri : IRI := B ++ "#TaskTree"
def issueTreeIri : IRI := B ++ "#IssueTree"
def vProjectTreeIri : IRI := B ++ "#VirtualProjectTree"
def vMilestoneTreeIri : IRI := B ++ "#VirtualMilestoneTree"
def vTaskTreeIri : IRI := B ++ "#VirtualTaskTree"
def vIssueTreeIri : IRI := B ++ "#VirtualIssueTree"

/-- `snippets/project-tree.ttl`, lines 5-69, triple by triple (blank nodes `_:r1` ... `_:r5`
    for the five `st:references` objects). -/
def projectTreeGraph : Graph :=
  [ T (I B) (st .describedBy) (I (exc ++ "project-en")),
    T (I B) (st .describedBy) (I (exc ++ "project-es")),
    T (I B) (st .describedBy) (I (exc ++ "project-nl")),
    T (I B) (st .describedBy) (I (exc ++ "project-ko")),
    T (I projectTreeIri) rdfType (I (st .ShapeTree)),
    T (I projectTreeIri) (st .expectsType) (I (st .Container)),
    T (I projectTreeIri) (st .shape) (I (exc ++ "ProjectShape")),
    T (I projectTreeIri) (st .contains) (I milestoneTreeIri),
    T (I milestoneTreeIri) rdfType (I (st .ShapeTree)),
    T (I milestoneTreeIri) (st .expectsType) (I (st .Container)),
    T (I milestoneTreeIri) (st .shape) (I (exc ++ "MilestoneShape")),
    T (I milestoneTreeIri) (st .contains) (I taskTreeIri),
    T (I milestoneTreeIri) (st .contains) (I issueTreeIri),
    T (I taskTreeIri) rdfType (I (st .ShapeTree)),
    T (I taskTreeIri) (st .expectsType) (I (st .Container)),
    T (I taskTreeIri) (st .shape) (I (exc ++ "TaskShape")),
    T (I taskTreeIri) (st .contains) (I (st .NonRDFResourceTree)),
    T (I issueTreeIri) rdfType (I (st .ShapeTree)),
    T (I issueTreeIri) (st .expectsType) (I (st .Container)),
    T (I issueTreeIri) (st .shape) (I (exc ++ "IssueShape")),
    T (I issueTreeIri) (st .contains) (I (st .NonRDFResourceTree)),
    T (I vProjectTreeIri) rdfType (I (st .ShapeTree)),
    T (I vProjectTreeIri) (st .expectsType) (I (st .Resource)),
    T (I vProjectTreeIri) (st .shape) (I (exc ++ "ProjectShape")),
    T (I vProjectTreeIri) (st .references) (.bnode "r1"),
    T (.bnode "r1") (st .referencesShapeTree) (I vMilestoneTreeIri),
    T (.bnode "r1") (st .viaShapePath) (S "@ex:ProjectShape~ex:hasMilestone"),
    T (I vMilestoneTreeIri) rdfType (I (st .ShapeTree)),
    T (I vMilestoneTreeIri) (st .expectsType) (I (st .Resource)),
    T (I vMilestoneTreeIri) (st .shape) (I (exc ++ "MilestoneShape")),
    T (I vMilestoneTreeIri) (st .references) (.bnode "r2"),
    T (.bnode "r2") (st .referencesShapeTree) (I vTaskTreeIri),
    T (.bnode "r2") (st .viaPredicate) (I (exc ++ "hasTask")),
    T (I vMilestoneTreeIri) (st .references) (.bnode "r3"),
    T (.bnode "r3") (st .referencesShapeTree) (I vIssueTreeIri),
    T (.bnode "r3") (st .viaPredicate) (I (exc ++ "hasIssue")),
    T (I vTaskTreeIri) rdfType (I (st .ShapeTree)),
    T (I vTaskTreeIri) (st .expectsType) (I (st .Resource)),
    T (I vTaskTreeIri) (st .shape) (I (exc ++ "TaskShape")),
    T (I vTaskTreeIri) (st .references) (.bnode "r4"),
    T (.bnode "r4") (st .referencesShapeTree) (I (st .NonRDFResourceTree)),
    T (.bnode "r4") (st .viaShapePath) (S "@ex:TaskShape~ex:hasAttachment"),
    T (I vIssueTreeIri) rdfType (I (st .ShapeTree)),
    T (I vIssueTreeIri) (st .expectsType) (I (st .Container)),
    T (I vIssueTreeIri) (st .shape) (I (exc ++ "IssueShape")),
    T (I vIssueTreeIri) (st .references) (.bnode "r5"),
    T (.bnode "r5") (st .referencesShapeTree) (I (st .NonRDFResourceTree)),
    T (.bnode "r5") (st .viaShapePath) (S "@ex:IssueShape~ex:hasAttachment") ]

/-- The eight trees, as the document states them. -/
def projectTree : ShapeTree :=
  { id := projectTreeIri, expectsType := .container, shape := some (exc ++ "ProjectShape"),
    contains := [milestoneTreeIri] }
def milestoneTree : ShapeTree :=
  { id := milestoneTreeIri, expectsType := .container, shape := some (exc ++ "MilestoneShape"),
    contains := [taskTreeIri, issueTreeIri] }
def taskTree : ShapeTree :=
  { id := taskTreeIri, expectsType := .container, shape := some (exc ++ "TaskShape"),
    contains := [st .NonRDFResourceTree] }
def issueTree : ShapeTree :=
  { id := issueTreeIri, expectsType := .container, shape := some (exc ++ "IssueShape"),
    contains := [st .NonRDFResourceTree] }
def vProjectTree : ShapeTree :=
  { id := vProjectTreeIri, expectsType := .resource, shape := some (exc ++ "ProjectShape"),
    references := [{ referencesShapeTree := vMilestoneTreeIri,
                     via := .shapePath "@ex:ProjectShape~ex:hasMilestone" }] }
def vMilestoneTree : ShapeTree :=
  { id := vMilestoneTreeIri, expectsType := .resource, shape := some (exc ++ "MilestoneShape"),
    references := [{ referencesShapeTree := vTaskTreeIri, via := .predicate (exc ++ "hasTask") },
                   { referencesShapeTree := vIssueTreeIri, via := .predicate (exc ++ "hasIssue") }] }
def vTaskTree : ShapeTree :=
  { id := vTaskTreeIri, expectsType := .resource, shape := some (exc ++ "TaskShape"),
    references := [{ referencesShapeTree := st .NonRDFResourceTree,
                     via := .shapePath "@ex:TaskShape~ex:hasAttachment" }] }
def vIssueTree : ShapeTree :=
  { id := vIssueTreeIri, expectsType := .container, shape := some (exc ++ "IssueShape"),
    references := [{ referencesShapeTree := st .NonRDFResourceTree,
                     via := .shapePath "@ex:IssueShape~ex:hasAttachment" }] }

def exTrees : List ShapeTree :=
  [projectTree, milestoneTree, taskTree, issueTree, vProjectTree, vMilestoneTree, vTaskTree,
   vIssueTree]

/-- Every tree of the snippet conforms to `<#ShapeTreeShape>`. -/
theorem projectTree_conforms :
    exTrees.all (fun t => conformsShapeTree projectTreeGraph 3 (.iri t.id)) = true := by
  decide +kernel

/-- Reading the snippet gives exactly the trees above. -/
theorem projectTree_parse :
    exTrees.all (fun t => parseShapeTree projectTreeGraph t.id == some t) = true := by
  decide +kernel

/-- All trees are well-formed (2.1: `st:contains` only on containers). -/
theorem projectTree_wf : exTrees.all ShapeTree.wf = true := by decide +kernel

/-- `<#ShapeTreeShape>` rejects a tree that is a `st:Resource` but has `st:contains`. -/
theorem schema_rejects_contains_on_resource :
    conformsShapeTree
      [T (I "urn:t") rdfType (I (st .ShapeTree)), T (I "urn:t") (st .expectsType) (I (st .Resource)),
       T (I "urn:t") (st .contains) (I "urn:u")] 2 (I "urn:t") = false := by decide +kernel

/-- ... and one with two types (no `EXTRA` on `rdf:type`). -/
theorem schema_rejects_extra_type :
    conformsShapeTree
      [T (I "urn:t") rdfType (I (st .ShapeTree)), T (I "urn:t") rdfType (I "urn:Other"),
       T (I "urn:t") (st .expectsType) (I (st .Resource))] 2 (I "urn:t") = false := by
  decide +kernel

/-- `<#ReferenceShape>` rejects a reference with both `st:viaShapePath` and `st:viaPredicate`. -/
theorem schema_rejects_two_vias :
    conformsReference
      [T (.bnode "r") (st .referencesShapeTree) (I "urn:t"),
       T (.bnode "r") (st .viaShapePath) (S "@ex:S~ex:p"),
       T (.bnode "r") (st .viaPredicate) (I "urn:p")] (.bnode "r") = false := by decide +kernel

/-! ## Managers (3.2 figures) -/

def sx : String := "http://www.example/ns/ex#"
def projectsUri : IRI := "https://storage.example/data/projects/"
def projectsMgr : IRI := "https://storage.example/data/projects/.shapetree"
def task48Uri : IRI := "https://storage.example/data/projects/project-1/milestone-A/task-48"
/-- The URI of the manager of `task-48` is not given; the `.shapetree` convention of the other
    examples is assumed. -/
def task48Mgr : IRI := task48Uri ++ ".shapetree"

/-- `snippets/manager-multiple.ttl`, served at `.../data/projects/.shapetree`. -/
def managerMultipleGraph : Graph :=
  let m := projectsMgr
  [ T (I m) rdfType (I (st .Manager)),
    T (I m) (st .hasAssignment) (I (m ++ "#assignment1")),
    T (I m) (st .hasAssignment) (I (m ++ "#assignment2")),
    T (I (m ++ "#assignment1")) (st .assigns) (I (sx ++ "DataCollectionTree")),
    T (I (m ++ "#assignment1")) (st .manages) (I projectsUri),
    T (I (m ++ "#assignment1")) (st .hasRootAssignment)
      (I "https://storage.example/data/.shapetree#assignment1"),
    T (I (m ++ "#assignment1")) (st .focusNode) (I (projectsUri ++ "#collection")),
    T (I (m ++ "#assignment1")) (st .shape) (I (sx ++ "DataCollectionShape")),
    T (I (m ++ "#assignment2")) (st .assigns) (I (sx ++ "ProjectCollectionTree")),
    T (I (m ++ "#assignment2")) (st .manages) (I projectsUri),
    T (I (m ++ "#assignment2")) (st .hasRootAssignment) (I (m ++ "#assignment2")),
    T (I (m ++ "#assignment2")) (st .focusNode) (I (projectsUri ++ "#collection")),
    T (I (m ++ "#assignment2")) (st .shape) (I (sx ++ "ProjectCollectionShape")) ]

def asn1 : Assignment :=
  { id := projectsMgr ++ "#assignment1", assigns := sx ++ "DataCollectionTree",
    manages := projectsUri, hasRootAssignment := "https://storage.example/data/.shapetree#assignment1",
    focusNode := some (projectsUri ++ "#collection"), shape := some (sx ++ "DataCollectionShape") }
def asn2 : Assignment :=
  { id := projectsMgr ++ "#assignment2", assigns := sx ++ "ProjectCollectionTree",
    manages := projectsUri, hasRootAssignment := projectsMgr ++ "#assignment2",
    focusNode := some (projectsUri ++ "#collection"), shape := some (sx ++ "ProjectCollectionShape") }
def managerMultiple : Manager := { uri := projectsMgr, assignments := [asn1, asn2] }

/-- `snippets/manager-single.ttl`. -/
def managerSingleGraph : Graph :=
  let m := task48Mgr
  [ T (I m) rdfType (I (st .Manager)),
    T (I m) (st .hasAssignment) (I (m ++ "#assignment1")),
    T (I (m ++ "#assignment1")) (st .assigns) (I (sx ++ "TaskTree")),
    T (I (m ++ "#assignment1")) (st .manages) (I task48Uri),
    T (I (m ++ "#assignment1")) (st .hasRootAssignment) (I (projectsMgr ++ "#assignment2")),
    T (I (m ++ "#assignment1")) (st .focusNode) (I (task48Uri ++ "#task")),
    T (I (m ++ "#assignment1")) (st .shape) (I (sx ++ "ProjectCollectionShape")) ]

def managerSingle : Manager :=
  { uri := task48Mgr,
    assignments := [{ id := task48Mgr ++ "#assignment1", assigns := sx ++ "TaskTree",
                      manages := task48Uri, hasRootAssignment := projectsMgr ++ "#assignment2",
                      focusNode := some (task48Uri ++ "#task"),
                      shape := some (sx ++ "ProjectCollectionShape") }] }

theorem managerMultiple_parse : parseManager managerMultipleGraph projectsMgr = some managerMultiple :=
  by decide +kernel
theorem managerSingle_parse : parseManager managerSingleGraph task48Mgr = some managerSingle := by
  decide +kernel

/-- Both managers meet the prose conditions of 3.1 / 3.2 (one or more assignments, all for the
    same managed resource, focus node and shape together). -/
theorem managers_wf : managerMultiple.wf = true ∧ managerSingle.wf = true := by decide +kernel

/-- Observation: the document's manager examples do not type their assignments
    `a st:Assignment`, which `<#AssignmentShape>` requires, so they fail `<#ManagerShape>`. -/
theorem managers_fail_schema :
    conformsManager managerMultipleGraph (I projectsMgr) = false ∧
    conformsManager managerSingleGraph (I task48Mgr) = false := by decide +kernel

/-- With the types added (the serialisation `Manager.toGraph`) both conform. -/
theorem managers_typed_conform :
    conformsManager managerMultiple.toGraph (I projectsMgr) = true ∧
    conformsManager managerSingle.toGraph (I task48Mgr) = true := by decide +kernel

/-- Serialisation and extraction agree on the examples. -/
theorem managers_roundtrip :
    parseManager managerMultiple.toGraph projectsMgr = some managerMultiple ∧
    parseManager managerSingle.toGraph task48Mgr = some managerSingle := by decide +kernel

/-! ## "Navigating a physical shape tree hierarchy" (3.2 table) -/

/-- A row: managed resource, its shape trees, their root shape trees, their root managed
    resources (the table's four columns, the `/data/` prefix written out). -/
structure NavRow where
  resource : IRI
  trees : List IRI
  rootTrees : List IRI
  rootResources : List IRI

def navRows : List NavRow :=
  [ ⟨"https://storage.example/data/", [sx ++ "DataTree"], [sx ++ "DataTree"],
      ["https://storage.example/data/"]⟩,
    ⟨projectsUri, [sx ++ "DataCollectionTree", sx ++ "ProjectCollectionTree"],
      [sx ++ "DataTree", sx ++ "ProjectCollectionTree"],
      ["https://storage.example/data/", projectsUri]⟩,
    ⟨task48Uri, [sx ++ "TaskTree"], [sx ++ "ProjectCollectionTree"], [projectsUri]⟩ ]

/-- The root managed resource an assignment points to, through the manager document of its
    root assignment (`<resource>.shapetree#...`). -/
def rootResourceOf (a : Assignment) : Option IRI :=
  [ "https://storage.example/data/", projectsUri ].find?
    (fun r => (a.hasRootAssignment.startsWith (r ++ ".shapetree#")))

/-- The manager examples agree with the table: for each assignment, its tree is in the row and
    its root assignment lives in the manager of the row's root managed resource, in the same
    position. -/
theorem managers_match_table :
    (managerMultiple.assignments.map (·.assigns) = (navRows.getD 1 ⟨"", [], [], []⟩).trees) ∧
    (managerMultiple.assignments.map rootResourceOf =
      (navRows.getD 1 ⟨"", [], [], []⟩).rootResources.map some) ∧
    (managerSingle.assignments.map (·.assigns) = (navRows.getD 2 ⟨"", [], [], []⟩).trees) ∧
    (managerSingle.assignments.map rootResourceOf =
      (navRows.getD 2 ⟨"", [], [], []⟩).rootResources.map some) := by decide +kernel

/-- Observation: in `manager-single.ttl` the assignment of `ex:TaskTree` names the shape
    `ex:ProjectCollectionShape`, while the assignment of `ex:ProjectCollectionTree` in
    `manager-multiple.ttl` names the same shape; 3.2 requires the assignment's `st:shape` to be
    that of its tree, so at most one of the two can agree with its tree (if `ex:TaskTree` and
    `ex:ProjectCollectionTree` have different shapes, as in `project-tree.ttl` where the task
    tree has `ex:TaskShape`). -/
theorem managerSingle_shape_suspicious :
    ∀ t : ShapeTree, t.id = sx ++ "TaskTree" → t.shape = some (sx ++ "TaskShape") →
      (managerSingle.assignments.all (·.agreesWith t)) = false := by
  intro t h1 h2
  simp [managerSingle, Assignment.agreesWith, h1, h2]

/-! ## 5.1 Discover example -/

/-- Observation: in 5.1 the `HEAD` answer links the manager `https://storage.example/meta/c560224b`
    but step 4 then `GET`s `https://storage.example/data/projects/.shapetree`. -/
theorem discover_example_uris_differ :
    ("https://storage.example/meta/c560224b" : IRI) ≠ projectsMgr := by decide +kernel

/-- The manager of the 5.1 `GET` answer (one assignment, `assignment1` of the multiple
    example). -/
def managerDiscovered : Manager := { uri := projectsMgr, assignments := [asn1] }

/-- A network serving the 5.1 example, with the `managedBy` link pointing at the manager that
    step 4 retrieves. -/
def net51 (managerPresent : Bool) : Net := fun req =>
  if req.target == projectsUri then
    { status := .ok, links := [{ target := projectsMgr, rel := st .managedBy },
                               { target := ldpContainer, rel := "type" }] }
  else if req.target == projectsMgr && managerPresent then
    { status := .ok, body := .rdf (managerMultipleGraph.filter (fun t =>
        !(t.s == I (projectsMgr ++ "#assignment2") ||
          t.o == I (projectsMgr ++ "#assignment2")))) }
  else { status := .notFound }

/-- 5.1: with the manager present the resource is managed and the manager is returned. -/
theorem discover_example_managed :
    discover (net51 true) false projectsUri = (.managed managerDiscovered, some projectsMgr) := by
  decide +kernel

/-- 5.1 step 5: `404 Not Found` on the manager: unmanaged. -/
theorem discover_example_404 :
    discover (net51 false) false projectsUri = (.unmanaged, some projectsMgr) := by
  decide +kernel

/-! ## 5.2 / 5.3 client examples -/

/-- A small environment for the client examples: the trees named by the managers (their
    definitions are not in the document; the shapes are those of the assignments), the
    `.shapetree` convention, and assignment IRIs `#assignmentN`. -/
def clientEnv : Env :=
  { conforms := fun _ _ _ => true
    trees := fun i =>
      if i == sx ++ "ProjectCollectionTree" then
        some { id := i, expectsType := .container, shape := some (sx ++ "ProjectCollectionShape") }
      else if i == sx ++ "DataCollectionTree" then
        some { id := i, expectsType := .container, shape := some (sx ++ "DataCollectionShape") }
      else none
    managerUriOf := fun u => u ++ ".shapetree"
    primaryOf := fun m => if m == projectsMgr then some projectsUri else none
    nameOf := fun _ => ""
    parentOf := fun _ => none
    mintChild := fun c _ => c ++ "new"
    freshAssignmentId := fun m as =>
      m ++ (["#assignment1", "#assignment2", "#assignment3", "#assignment4"].getD as.length "#assignmentN") }

/-- 5.2 client example: planting `ex:ProjectCollectionTree` on `/data/projects/` (managed by the
    one assignment of 5.1) with focus node `#collection` sends the `PUT` of the document, whose
    body is the manager of `manager-multiple.ttl`. -/
theorem plant_client_example :
    (plantClient clientEnv (net51 true) projectsUri (sx ++ "ProjectCollectionTree")
        (some (projectsUri ++ "#collection"))).map
      (fun r => (r.method, r.target, match r.body with
        | .rdf g => parseManager g projectsMgr
        | _ => none)) =
    .ok (.put, projectsMgr, some managerMultiple) := by decide +kernel

/-- A network serving the manager of `manager-multiple.ttl`. -/
def netMultiple (single : Bool) : Net := fun req =>
  if req.target == projectsUri then
    { status := .ok, links := [{ target := projectsMgr, rel := st .managedBy }] }
  else if req.target == projectsMgr then
    { status := .ok, body := .rdf (if single then managerDiscovered.toGraph else managerMultipleGraph) }
  else { status := .notFound }

/-- 5.3 client: with two assignments, unplanting one sends a `PUT` that removes it. -/
theorem unplant_client_put :
    (unplantClient (netMultiple false) projectsUri (sx ++ "ProjectCollectionTree")).map
      (fun r => (r.method, r.target, match r.body with
        | .rdf g => parseManager g projectsMgr
        | _ => none)) =
    .ok (.put, projectsMgr, some managerDiscovered) := by decide +kernel

/-- 5.3 client: with a single assignment, the `DELETE` of the document. -/
theorem unplant_client_delete :
    unplantClient (netMultiple true) projectsUri (sx ++ "DataCollectionTree") =
    .ok { method := .delete, target := projectsMgr } := by decide +kernel

/-- 5.3 client step 2: failure when no assignment assigns the tree. -/
theorem unplant_client_fails :
    unplantClient (netMultiple false) projectsUri (sx ++ "TaskTree") =
    .error .notExactlyOneAssignment := by decide +kernel

/-- 5.4 client: the two `Link` headers. -/
theorem create_client_links :
    (createClient .post projectsUri (some (sx ++ "ProjectTree")) (some "urn:fn") .none).links =
    [{ target := sx ++ "ProjectTree", rel := "https://w3id.org/shapetrees#TargetShapeTree" },
     { target := "urn:fn", rel := "https://w3id.org/shapetrees#FocusNode" }] := by decide +kernel

/-! ## 7 Descriptions (the document gives no description example; a constructed one) -/

def descGraph (label : Term) (narrower : List IRI) : Graph :=
  [ T (I "urn:d") rdfType (I (st .Description)),
    T (I "urn:d") (st .inDescriptionSet) (I "urn:set"),
    T (I "urn:set") rdfType (I (st .DescriptionSet)),
    T (I "urn:set") (st .usesLanguage) (.lit "en" xsdLanguage none),
    T (I "urn:d") (st .describes) (I projectTreeIri),
    T (I "urn:d") skosPrefLabel label ] ++
  narrower.map (fun n => T (I "urn:d") skosNarrower (I n))

def tagOk (s : String) : Bool := s == "en"

theorem description_conforms :
    conformsDescription tagOk (descGraph (S "Project") ["urn:d2"]) (I "urn:d") = true := by
  decide +kernel

/-- Observation: a language-tagged label (natural for a description set with
    `st:usesLanguage`) fails `skos:prefLabel xsd:string`. -/
theorem description_langString_fails :
    conformsDescription tagOk (descGraph (.lit "Project" rdfLangString (some "en")) [])
      (I "urn:d") = false := by decide +kernel

/-- Observation: `skos:narrower IRI ?` allows at most one narrower link, although 7.1 speaks of a
    poly-hierarchy. -/
theorem description_two_narrower_fails :
    conformsDescription tagOk (descGraph (S "Project") ["urn:d2", "urn:d3"]) (I "urn:d") = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.ShapeTrees.Examples
