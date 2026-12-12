import Owl2Verify.SemWeb.Full.ShapeTrees.Base
/-!
  Owl2Verify.SemWeb.Full.ShapeTrees.Tree

  Sections 2 (Shape Tree), 2.1 (Shape Tree Schema), 3 (Assigning Shape Trees: manager and
  assignment), 3.3 (Shape Tree Manager Schema) and 7 (Describing Shape Trees):

  * the abstract syntax of shape trees, references, managers, assignments, descriptions and
    description sets, with the well-formedness conditions stated in prose;
  * the ShEx schema `shapetrees-schema.shex`, all eight shapes, hand-compiled into Boolean
    conformance checks over an RDF graph (the general ShEx semantics is not imported; for this
    schema the checks below are exactly its meaning: open shapes, no EXTRA, so every arc with a
    mentioned predicate must match);
  * extraction of the abstract syntax from a graph and serialisation back to a graph.
-/

namespace Owl2Verify.SemWeb.Full.ShapeTrees

/-! ## ShEx helpers -/

/-- Arcs `n p ?o` as a set (duplicates removed: an RDF graph is a set). -/
def arcs (g : Graph) (n : Term) (p : IRI) : List Term := (objects g n p).eraseDups

/-- Cardinality `{1}` with a value test. -/
def exactlyOne (xs : List Term) (f : Term → Bool) : Bool :=
  match xs with
  | [x] => f x
  | _ => false

/-- Cardinality `?` with a value test. -/
def atMostOne (xs : List Term) (f : Term → Bool) : Bool :=
  match xs with
  | [] => true
  | [x] => f x
  | _ => false

/-- Cardinality `+` with a value test. -/
def atLeastOne (xs : List Term) (f : Term → Bool) : Bool := !xs.isEmpty && xs.all f

/-- ShEx datatype constraint `xsd:string`: a literal typed `xsd:string` without language tag. -/
def isStringLit : Term → Bool
  | .lit _ dt none => dt == xsdString
  | _ => false

/-- ShEx datatype constraint `xsd:language`; the lexical-form test (BCP 47) is a parameter. -/
def isLanguageLit (tagOk : String → Bool) : Term → Bool
  | .lit lex dt none => dt == xsdLanguage && tagOk lex
  | _ => false

/-- The value set `[st:x ...]`. -/
def inValues (xs : List StTerm) (t : Term) : Bool := xs.any (fun x => t == .iri x.iri)

/-! ## 2.1 Shape Tree Schema -/

/-- `<#ReservedShapeTree> [ st:ResourceTree st:ContainerTree st:NonRDFResourceTree ]`. -/
def isReservedShapeTree (t : Term) : Bool :=
  inValues [.ResourceTree, .ContainerTree, .NonRDFResourceTree] t

/-- `<#ReferenceShape> { st:referencesShapeTree IRI ; ( st:viaShapePath xsd:string |
    st:viaPredicate IRI ) }`. -/
def conformsReference (g : Graph) (n : Term) : Bool :=
  exactlyOne (arcs g n (st .referencesShapeTree)) Term.isIri &&
  (let sp := arcs g n (st .viaShapePath)
   let vp := arcs g n (st .viaPredicate)
   (exactlyOne sp isStringLit && vp.isEmpty) || (sp.isEmpty && exactlyOne vp Term.isIri))

/-- `<#ShapeTreeShape>` (lines 7-18), with `<#LocalOrExternalShape>` (lines 20-22)
    inlined for the `st:contains` arcs:
    `@<#ShapeTreeShape> OR ((@<#ReservedShapeTree> OR IRI) AND {})`. The recursion through
    `@<#ShapeTreeShape>` is bounded by `fuel` (nesting depth of blank-node trees). -/
def conformsShapeTree (g : Graph) : Nat → Term → Bool
  | 0, _ => false
  | fuel + 1, n =>
    exactlyOne (arcs g n rdfType) (inValues [.ShapeTree]) &&
    (let et := arcs g n (st .expectsType)
     let cs := arcs g n (st .contains)
     (exactlyOne et (inValues [.Container]) &&
        cs.all (fun c => conformsShapeTree g fuel c || ((isReservedShapeTree c || c.isIri) && true)))
     || (exactlyOne et (inValues [.Resource, .NonRDFResource]) && cs.isEmpty)) &&
    atMostOne (arcs g n rdfsLabel) isStringLit &&
    (arcs g n (st .references)).all (conformsReference g) &&
    atMostOne (arcs g n (st .shape)) Term.isIri

/-- `<#LocalOrExternalShape>` on its own. The `{}` conjunct is the empty shape, which every
    node satisfies. -/
def conformsLocalOrExternal (g : Graph) (fuel : Nat) (n : Term) : Bool :=
  conformsShapeTree g fuel n || ((isReservedShapeTree n || n.isIri) && true)

/-- Observation: every IRI satisfies `<#LocalOrExternalShape>`, so a contained tree named by an
    IRI is never checked against `<#ShapeTreeShape>` through `st:contains`. -/
theorem localOrExternal_any_iri (g : Graph) (fuel : Nat) (i : IRI) :
    conformsLocalOrExternal g fuel (.iri i) = true := by
  simp [conformsLocalOrExternal, Term.isIri]

/-! ## 2 Shape tree: abstract syntax -/

/-- 2: a shape tree reference is linked "via either `st:viaShapePath`, or `st:viaPredicate`". -/
inductive Via where
  | shapePath (p : String)
  | predicate (p : IRI)
  deriving DecidableEq, Repr

/-- 2: "A shape tree reference identifies the shape tree to be referenced via
    `st:referencesShapeTree`, and the shape path through which it is linked". -/
structure Reference where
  referencesShapeTree : IRI
  via : Via
  deriving DecidableEq, Repr

/-- 2: "A shape tree is a machine-readable template describing the expected layout of a tree of
    resources in a container-based ecosystem". One field per property of the section-2 list.
    Contained trees are named by IRIs (inline blank-node trees are assumed skolemised). -/
structure ShapeTree where
  id : IRI
  expectsType : ResourceType
  label : Option String := none
  shape : Option IRI := none
  contains : List IRI := []
  references : List Reference := []
  deriving DecidableEq, Repr

/-- 2.1 schema restriction stated in the ShEx one-of: `st:contains` only with
    `st:expectsType st:Container` (2: "`st:contains` ... asserts that a managed resource is a
    container"). -/
def ShapeTree.wf (t : ShapeTree) : Bool := t.contains.isEmpty || t.expectsType == .container

/-- The three reserved trees of `shapetrees.ttl`. -/
def nonRDFResourceTree : ShapeTree := { id := st .NonRDFResourceTree, expectsType := .nonRDF }
def resourceTree : ShapeTree := { id := st .ResourceTree, expectsType := .resource }
def containerTree : ShapeTree := { id := st .ContainerTree, expectsType := .container }
def reservedTrees : List ShapeTree := [resourceTree, containerTree, nonRDFResourceTree]

/-- Extract a reference from the graph (requires `<#ReferenceShape>`). -/
def parseReference (g : Graph) (n : Term) : Option Reference :=
  if conformsReference g n then
    match arcs g n (st .referencesShapeTree), arcs g n (st .viaShapePath),
          arcs g n (st .viaPredicate) with
    | [.iri t], [.lit p _ _], [] => some { referencesShapeTree := t, via := .shapePath p }
    | [.iri t], [], [.iri p] => some { referencesShapeTree := t, via := .predicate p }
    | _, _, _ => none
  else none

/-- Extract the shape tree named `id` from `g`; `none` unless it conforms to
    `<#ShapeTreeShape>` (one level: contained trees are IRIs). -/
def parseShapeTree (g : Graph) (id : IRI) : Option ShapeTree :=
  let n := Term.iri id
  if conformsShapeTree g 2 n then
    match arcs g n (st .expectsType) with
    | [.iri e] =>
      match ResourceType.ofIri? e with
      | none => none
      | some et =>
        some { id := id, expectsType := et,
               label := match arcs g n rdfsLabel with | [.lit l _ _] => some l | _ => none,
               shape := match arcs g n (st .shape) with | [.iri s] => some s | _ => none,
               contains := (arcs g n (st .contains)).filterMap Term.asIri?,
               references := (arcs g n (st .references)).filterMap (parseReference g) }
    | _ => none
  else none

/-! ## 3.1 Shape Tree Manager, 3.2 Shape Tree Assignment -/

/-- 3.2 table "Shape Tree Assignment properties": `st:assigns`, `st:manages`,
    `st:hasRootAssignment`, `st:focusNode`, `st:shape`; `id` is the assignment's own IRI. -/
structure Assignment where
  id : IRI
  assigns : IRI
  manages : IRI
  hasRootAssignment : IRI
  focusNode : Option IRI := none
  shape : Option IRI := none
  deriving DecidableEq, Repr

/-- 3.1: "A shape tree manager associates a managed resource with one or more shape trees"; its
    property is `st:hasAssignment`. `uri` is the manager resource. -/
structure Manager where
  uri : IRI
  assignments : List Assignment
  deriving DecidableEq, Repr

/-- The managed resource of a manager (that of its first assignment). -/
def Manager.managed? (m : Manager) : Option IRI := m.assignments.head?.map (·.manages)

/-- 3.2: "A root shape tree assignment is set by the Plant Operation, and any subsequent
    assignment applied within that managed hierarchy reference it via
    `st:hasRootAssignment`."  An assignment is a root when it references itself. -/
def Assignment.isRoot (a : Assignment) : Bool := a.hasRootAssignment == a.id

/-- Manager well-formedness:
    * 3.1 "A shape tree manager includes one or more shape tree assignments";
    * 3.2 "If there is more than one shape tree assignment in a shape tree manager, they must all
      apply to the same managed resource";
    * 3.3 schema `( st:focusNode IRI ; st:shape IRI ) ?`: both or neither;
    * assignment IRIs are distinct (they are RDF nodes of one graph). -/
def Manager.wf (m : Manager) : Bool :=
  !m.assignments.isEmpty &&
  (match m.managed? with
   | some r => m.assignments.all (·.manages == r)
   | none => false) &&
  m.assignments.all (fun a => a.focusNode.isSome == a.shape.isSome) &&
  (m.assignments.map (·.id)).eraseDups.length == m.assignments.length

/-- 3.2 table, `st:focusNode`: "only valid when the corresponding shape tree includes
    `st:shape`"; `st:shape`: "must be equivalent to `st:shape` in the corresponding shape
    tree". -/
def Assignment.agreesWith (a : Assignment) (t : ShapeTree) : Bool :=
  a.assigns == t.id && (a.focusNode.isNone || t.shape.isSome) && a.shape == t.shape

/-- 3.1: "No more than one shape tree manager may be associated with a managed resource." -/
def atMostOneManagerEach (ms : List Manager) : Bool :=
  ms.all fun m => (ms.filter (fun m' => m'.managed? == m.managed?)).length == 1

/-! ## 3.3 Shape Tree Manager Schema -/

/-- `<#AssignmentShape>` (lines 42-49). -/
def conformsAssignment (g : Graph) (n : Term) : Bool :=
  exactlyOne (arcs g n rdfType) (inValues [.Assignment]) &&
  exactlyOne (arcs g n (st .assigns)) Term.isIri &&
  exactlyOne (arcs g n (st .manages)) Term.isIri &&
  exactlyOne (arcs g n (st .hasRootAssignment)) Term.isIri &&
  (let fnA := arcs g n (st .focusNode)
   let shA := arcs g n (st .shape)
   (fnA.isEmpty && shA.isEmpty) || (exactlyOne fnA Term.isIri && exactlyOne shA Term.isIri))

/-- `<#ManagerShape>` (lines 37-40). -/
def conformsManager (g : Graph) (n : Term) : Bool :=
  exactlyOne (arcs g n rdfType) (inValues [.Manager]) &&
  atLeastOne (arcs g n (st .hasAssignment)) (conformsAssignment g)

/-- Extract one assignment (needs the four mandatory properties, the type is not required so
    that the document's examples, which omit it, can be read; see Observations). -/
def parseAssignment (g : Graph) (n : Term) : Option Assignment :=
  match n, arcs g n (st .assigns), arcs g n (st .manages), arcs g n (st .hasRootAssignment) with
  | .iri i, [.iri t], [.iri r], [.iri ra] =>
    some { id := i, assigns := t, manages := r, hasRootAssignment := ra,
           focusNode := match arcs g n (st .focusNode) with | [.iri f] => some f | _ => none,
           shape := match arcs g n (st .shape) with | [.iri s] => some s | _ => none }
  | _, _, _, _ => none

/-- Extract the manager whose IRI is `uri` (requires `a st:Manager`). -/
def parseManager (g : Graph) (uri : IRI) : Option Manager :=
  let n := Term.iri uri
  if exactlyOne (arcs g n rdfType) (inValues [.Manager]) then
    let as := (arcs g n (st .hasAssignment)).filterMap (parseAssignment g)
    if as.length == (arcs g n (st .hasAssignment)).length && !as.isEmpty
    then some { uri := uri, assignments := as } else none
  else none

/-- Serialise an assignment as triples (with `a st:Assignment`). -/
def Assignment.toGraph (a : Assignment) : Graph :=
  let s := Term.iri a.id
  [⟨s, rdfType, .iri (st .Assignment)⟩, ⟨s, st .assigns, .iri a.assigns⟩,
   ⟨s, st .manages, .iri a.manages⟩, ⟨s, st .hasRootAssignment, .iri a.hasRootAssignment⟩] ++
  (match a.focusNode with | some f => [⟨s, st .focusNode, .iri f⟩] | none => []) ++
  (match a.shape with | some h => [⟨s, st .shape, .iri h⟩] | none => [])

/-- Serialise a manager. -/
def Manager.toGraph (m : Manager) : Graph :=
  ⟨.iri m.uri, rdfType, .iri (st .Manager)⟩ ::
  (m.assignments.map (fun a => (⟨.iri m.uri, st .hasAssignment, .iri a.id⟩ : Triple))) ++
  (m.assignments.flatMap Assignment.toGraph)

/-! ## 7 Describing Shape Trees -/

/-- 7.2 "Shape Tree Description Set properties": `st:usesLanguage`. -/
structure DescriptionSet where
  id : IRI
  usesLanguage : String
  deriving DecidableEq, Repr

/-- 7.1 "Shape Tree Description properties". -/
structure Description where
  id : IRI
  describes : IRI
  inDescriptionSet : IRI
  prefLabel : String
  definition : Option String := none
  describesInstance : Option IRI := none
  narrower : Option IRI := none
  broader : Option IRI := none
  deriving DecidableEq, Repr

/-- `<#DescriptionSetShape>` (lines 51-54). -/
def conformsDescriptionSet (tagOk : String → Bool) (g : Graph) (n : Term) : Bool :=
  exactlyOne (arcs g n rdfType) (inValues [.DescriptionSet]) &&
  exactlyOne (arcs g n (st .usesLanguage)) (isLanguageLit tagOk)

/-- `<#DescriptionShape>` (lines 56-65). -/
def conformsDescription (tagOk : String → Bool) (g : Graph) (n : Term) : Bool :=
  exactlyOne (arcs g n rdfType) (inValues [.Description]) &&
  exactlyOne (arcs g n (st .inDescriptionSet)) (conformsDescriptionSet tagOk g) &&
  exactlyOne (arcs g n (st .describes)) Term.isIri &&
  atMostOne (arcs g n (st .describesInstance)) Term.isIri &&
  exactlyOne (arcs g n skosPrefLabel) isStringLit &&
  atMostOne (arcs g n skosDefinition) isStringLit &&
  atMostOne (arcs g n skosNarrower) Term.isIri &&
  atMostOne (arcs g n skosBroader) Term.isIri

/-- 7.2: "An RDF resource containing one or more shape trees can OPTIONALLY be linked to a
    shape tree description set". The text names no property; the vocabulary's `st:describedBy`
    (range `st:DescriptionSet`) and the example `<> st:describedBy ...` are used. -/
def describedBySets (g : Graph) (doc : IRI) : List IRI :=
  (arcs g (.iri doc) (st .describedBy)).filterMap Term.asIri?

/-- 7.1 `st:describesInstance`: "Identifies a predicate whose object value can be used to
    describe a managed instance of the described shape tree. The object value must be a
    literal." Checked on the instance data at the focus node. -/
def describesInstanceOk (d : Description) (inst : Graph) (focus : IRI) : Bool :=
  match d.describesInstance with
  | none => true
  | some p => (objects inst (.iri focus) p).all fun o => match o with
      | .lit _ _ _ => true
      | _ => false

/-- 7.1 `skos:narrower` / `skos:broader`: "a poly-hierarchy link between two shape tree
    descriptions in a shape tree description set"; 7.2 "SKOS constructs ... MAY be used to group
    or organize related shape trees in a given shape tree description set". The linked
    description must be in the same set. -/
def skosLinksInSet (ds : List Description) : Bool :=
  ds.all fun d =>
    [d.narrower, d.broader].all fun o => match o with
      | none => true
      | some x => ds.any (fun e => e.id == x && e.inDescriptionSet == d.inDescriptionSet)

/-- 7.2: "Each shape tree description set is made up of any number of shape tree
    descriptions": the members of a set. -/
def membersOf (ds : List Description) (set : IRI) : List Description :=
  ds.filter (·.inDescriptionSet == set)

end Owl2Verify.SemWeb.Full.ShapeTrees
