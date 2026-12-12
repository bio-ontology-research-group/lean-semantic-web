/-!
  Owl2Verify.SemWeb.Full.ShapeTrees.Base

  Shape Trees Specification (W3C Solid Community Group draft, 2 September 2026; normative text
  unchanged since the editor's draft of 3 December 2021 except for the namespace move to
  `https://w3id.org/shapetrees#`).  This file holds the local RDF and HTTP models, the
  namespaces, the vocabulary (`shapetrees.ttl`) as data with its integrity checks, and the
  resource-type table of section 2.

  Everything the document delegates (RDF syntaxes, the shape languages ShEx and SHACL,
  ShExPath, URI parsing, HTTP status selection) appears later as a parameter.
-/

namespace Owl2Verify.SemWeb.Full.ShapeTrees

/-- Decidable equality of `Except` values (for checking the results of the algorithms). -/
instance instDecEqExceptShapeTrees {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-! ## RDF (section 8 "Definitions": "triple", "RDF graph" imported from RDF 1.1) -/

/-- IRIs are kept as strings (absolute, already resolved). -/
abbrev IRI := String

/-- An RDF term (RDF 1.1 Concepts 3). Literals carry lexical form, datatype IRI and an optional
    language tag. -/
inductive Term where
  | iri (i : IRI)
  | bnode (b : String)
  | lit (lex : String) (dt : IRI) (lang : Option String)
  deriving DecidableEq, Repr

/-- 8 Definitions: "triple -- an RDF triple". Predicates are IRIs. -/
structure Triple where
  s : Term
  p : IRI
  o : Term
  deriving DecidableEq, Repr

/-- 8 Definitions: "RDF graph". A finite set of triples, as a list. -/
abbrev Graph := List Triple

/-- Objects of `s p ?o` in `g`. -/
def objects (g : Graph) (s : Term) (p : IRI) : List Term :=
  (g.filter (fun t => t.s == s && t.p == p)).map (·.o)

/-- Subjects of `?s p o` in `g`. -/
def subjects (g : Graph) (p : IRI) (o : Term) : List Term :=
  (g.filter (fun t => t.p == p && t.o == o)).map (·.s)

/-- The IRI of a term, if it is one. -/
def Term.asIri? : Term → Option IRI
  | .iri i => some i
  | _ => none

/-- Is the term an IRI (ShEx node constraint `IRI`)? -/
def Term.isIri : Term → Bool
  | .iri _ => true
  | _ => false

/-! ## Namespaces -/

def stNs : String := "https://w3id.org/shapetrees#"
def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNs : String := "http://www.w3.org/2000/01/rdf-schema#"
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"
def skosNs : String := "http://www.w3.org/2004/02/skos/core#"
def ldpNs : String := "http://www.w3.org/ns/ldp#"
def owlNs : String := "http://www.w3.org/2002/07/owl#"

def rdfType : IRI := rdfNs ++ "type"
def rdfsLabel : IRI := rdfsNs ++ "label"
def xsdString : IRI := xsdNs ++ "string"
def xsdLanguage : IRI := xsdNs ++ "language"
def rdfLangString : IRI := rdfNs ++ "langString"
def skosPrefLabel : IRI := skosNs ++ "prefLabel"
def skosDefinition : IRI := skosNs ++ "definition"
def skosNarrower : IRI := skosNs ++ "narrower"
def skosBroader : IRI := skosNs ++ "broader"
def ldpContains : IRI := ldpNs ++ "contains"
def ldpContainer : IRI := ldpNs ++ "Container"
def ldpBasicContainer : IRI := ldpNs ++ "BasicContainer"
def ldpNonRDFSource : IRI := ldpNs ++ "NonRDFSource"

/-! ## The Shape Trees vocabulary (`shapetrees.ttl`, plus the terms used only in the text) -/

/-- Every `st:` term that appears in the specification text, in its ShEx schema or in its
    vocabulary file. -/
inductive StTerm where
  | ShapeTree | expectsType | contains | references | shape
  | Container | Resource | NonRDFResource
  | Reference | referencesShapeTree | viaShapePath | viaPredicate
  | DescriptionSet | describedBy | usesLanguage
  | Description | describes | describesInstance | inDescriptionSet
  | Manager | hasAssignment | managedBy
  | Assignment | manages | hasRootAssignment | focusNode | assigns
  | NonRDFResourceTree | ResourceTree | ContainerTree
  | TargetShapeTree | FocusNode
  deriving DecidableEq, Repr

/-- The local name of each term. -/
def StTerm.local : StTerm → String
  | .ShapeTree => "ShapeTree" | .expectsType => "expectsType" | .contains => "contains"
  | .references => "references" | .shape => "shape" | .Container => "Container"
  | .Resource => "Resource" | .NonRDFResource => "NonRDFResource" | .Reference => "Reference"
  | .referencesShapeTree => "referencesShapeTree" | .viaShapePath => "viaShapePath"
  | .viaPredicate => "viaPredicate" | .DescriptionSet => "DescriptionSet"
  | .describedBy => "describedBy" | .usesLanguage => "usesLanguage"
  | .Description => "Description" | .describes => "describes"
  | .describesInstance => "describesInstance" | .inDescriptionSet => "inDescriptionSet"
  | .Manager => "Manager" | .hasAssignment => "hasAssignment" | .managedBy => "managedBy"
  | .Assignment => "Assignment" | .manages => "manages"
  | .hasRootAssignment => "hasRootAssignment" | .focusNode => "focusNode"
  | .assigns => "assigns" | .NonRDFResourceTree => "NonRDFResourceTree"
  | .ResourceTree => "ResourceTree" | .ContainerTree => "ContainerTree"
  | .TargetShapeTree => "TargetShapeTree" | .FocusNode => "FocusNode"

/-- The full IRI `https://w3id.org/shapetrees#<local>`. -/
def StTerm.iri (t : StTerm) : IRI := stNs ++ t.local

/-- All terms. -/
def StTerm.all : List StTerm :=
  [.ShapeTree, .expectsType, .contains, .references, .shape, .Container, .Resource,
   .NonRDFResource, .Reference, .referencesShapeTree, .viaShapePath, .viaPredicate,
   .DescriptionSet, .describedBy, .usesLanguage, .Description, .describes, .describesInstance,
   .inDescriptionSet, .Manager, .hasAssignment, .managedBy, .Assignment, .manages,
   .hasRootAssignment, .focusNode, .assigns, .NonRDFResourceTree, .ResourceTree, .ContainerTree,
   .TargetShapeTree, .FocusNode]

/-- `st:` shorthand. -/
def st (t : StTerm) : IRI := t.iri

/-- Kind of an entry in the vocabulary file. -/
inductive DeclKind where
  | cls | objectProperty | datatypeProperty | individualIri | instance
  deriving DecidableEq, Repr

/-- A range declaration: a class/datatype IRI, or `owl:oneOf ( ... )`. -/
inductive RangeSpec where
  | iri (c : IRI)
  | oneOf (xs : List IRI)
  deriving DecidableEq, Repr

/-- One entry of `shapetrees.ttl`. -/
structure Decl where
  term : StTerm
  kind : DeclKind
  domain : Option IRI := none
  range : Option RangeSpec := none
  /-- for the three reserved trees: their `st:expectsType`. -/
  expects : Option StTerm := none
  deriving DecidableEq, Repr

/-- `shapetrees.ttl` (dcterms:modified 2026-09-02), every entry, in file order. Comments and
    labels are not kept (they carry no formal content). -/
def vocabularyFile : List Decl :=
  [ { term := .ShapeTree, kind := .cls },
    { term := .expectsType, kind := .objectProperty, domain := some (st .ShapeTree),
      range := some (.oneOf [st .Container, st .Resource]) },
    { term := .contains, kind := .objectProperty, domain := some (st .ShapeTree),
      range := some (.iri (st .ShapeTree)) },
    { term := .references, kind := .objectProperty, domain := some (st .ShapeTree),
      range := some (.iri (st .Reference)) },
    { term := .shape, kind := .objectProperty, domain := some (st .ShapeTree) },
    { term := .Container, kind := .individualIri },
    { term := .Resource, kind := .individualIri },
    { term := .NonRDFResource, kind := .individualIri },
    { term := .Reference, kind := .cls },
    { term := .referencesShapeTree, kind := .datatypeProperty, domain := some (st .Reference),
      range := some (.iri (st .ShapeTree)) },
    { term := .viaShapePath, kind := .datatypeProperty, domain := some (st .Reference),
      range := some (.iri xsdString) },
    { term := .viaPredicate, kind := .datatypeProperty, domain := some (st .Reference) },
    { term := .DescriptionSet, kind := .cls },
    { term := .describedBy, kind := .objectProperty, range := some (.iri (st .DescriptionSet)) },
    { term := .usesLanguage, kind := .objectProperty,
      domain := some (stNs ++ "ShapeTreeDecoratorIndex"), range := some (.iri xsdLanguage) },
    { term := .Description, kind := .cls },
    { term := .describes, kind := .objectProperty, domain := some (st .Description),
      range := some (.iri (st .ShapeTree)) },
    { term := .describesInstance, kind := .objectProperty, domain := some (st .Description) },
    { term := .inDescriptionSet, kind := .objectProperty, domain := some (st .Description),
      range := some (.iri (st .DescriptionSet)) },
    { term := .Manager, kind := .cls },
    { term := .hasAssignment, kind := .objectProperty, range := some (.iri (st .Assignment)) },
    { term := .managedBy, kind := .objectProperty },
    { term := .Assignment, kind := .cls },
    { term := .manages, kind := .objectProperty, domain := some (st .Manager) },
    { term := .hasRootAssignment, kind := .objectProperty, range := some (.iri (st .Assignment)) },
    { term := .focusNode, kind := .objectProperty, domain := some (st .Assignment) },
    { term := .assigns, kind := .objectProperty, range := some (.iri (st .ShapeTree)) },
    { term := .NonRDFResourceTree, kind := .instance, expects := some .NonRDFResource },
    { term := .ResourceTree, kind := .instance, expects := some .Resource },
    { term := .ContainerTree, kind := .instance, expects := some .Container } ]

/-- Is the term declared in the vocabulary file? -/
def declared (t : StTerm) : Bool := vocabularyFile.any (·.term == t)

/-- Classes the vocabulary declares (as IRIs) plus the external ones it may use. -/
def declaredClassIris : List IRI :=
  (vocabularyFile.filter (·.kind == .cls)).map (·.term.iri)

/-- Integrity check: every `st:` class used as a domain or range is declared as a class. -/
def domainsRangesDeclared : Bool :=
  vocabularyFile.all fun d =>
    (match d.domain with
     | some c => !(c.startsWith stNs) || declaredClassIris.contains c
     | none => true) &&
    (match d.range with
     | some (.iri c) => !(c.startsWith stNs) || declaredClassIris.contains c
     | _ => true)

/-- Integrity check: each reserved tree's `st:expectsType` value is allowed by the declared
    range of `st:expectsType`. -/
def reservedTreesRespectRange : Bool :=
  let rng := (vocabularyFile.find? (·.term == .expectsType)).bind (·.range)
  vocabularyFile.all fun d =>
    match d.expects, rng with
    | some e, some (.oneOf xs) => xs.contains e.iri
    | _, _ => true

/-! ## Resource types (section 2 table) -/

/-- Section 2: "`st:expectsType` ... specifies that the described managed resource be one of
    these three types": `st:Resource` (regular RDF resource that is not a container),
    `st:Container` (RDF resource that uses server-managed metadata to enumerate nested
    resources), `st:NonRDFResource` (binaries or images). -/
inductive ResourceType where
  | resource | container | nonRDF
  deriving DecidableEq, Repr

def ResourceType.iri : ResourceType → IRI
  | .resource => st .Resource
  | .container => st .Container
  | .nonRDF => st .NonRDFResource

/-- Section 2: "`T` MUST be one of `st:Resource`, `st:Container`, or `st:NonRDFResource`." -/
def ResourceType.ofIri? (i : IRI) : Option ResourceType :=
  if i == st .Resource then some .resource
  else if i == st .Container then some .container
  else if i == st .NonRDFResource then some .nonRDF
  else none

theorem ResourceType.ofIri_iri (t : ResourceType) : ResourceType.ofIri? t.iri = some t := by
  cases t <;> decide +kernel

/-! ## HTTP (parameter model; the document defers status codes to the protocol, section 5) -/

inductive Method where
  | get | head | put | patch | post | delete
  deriving DecidableEq, Repr

/-- An HTTP `Link` header entry: target and relation type. -/
structure Link where
  target : IRI
  rel : IRI
  deriving DecidableEq, Repr

/-- Request and response bodies: none, an RDF graph (already parsed; RDF syntaxes are
    delegated), or uninterpreted binary content. -/
inductive Body where
  | none
  | rdf (g : Graph)
  | binary
  deriving DecidableEq, Repr

structure Request where
  method : Method
  target : IRI
  links : List Link := []
  body : Body := .none
  deriving DecidableEq, Repr

/-- Responses. Status codes are abstract outcomes: 5 "defer to the implementing protocol as to
    the appropriate status code". -/
inductive Status where
  | ok | created | noContent | notFound | rejected | failed
  deriving DecidableEq, Repr

structure Response where
  status : Status
  links : List Link := []
  body : Body := .none
  deriving DecidableEq, Repr

/-- Targets of the `Link` entries with relation `rel`. -/
def linkTargets (ls : List Link) (rel : IRI) : List IRI :=
  (ls.filter (·.rel == rel)).map (·.target)

/-- First target with relation `rel`. -/
def linkTarget? (ls : List Link) (rel : IRI) : Option IRI :=
  (linkTargets ls rel).head?

theorem linkTarget?_mem {ls : List Link} {rel x : IRI} (h : linkTarget? ls rel = some x) :
    { target := x, rel := rel : Link } ∈ ls := by
  unfold linkTarget? linkTargets at h
  generalize hl : List.filter (fun l => l.rel == rel) ls = fs at h
  cases fs with
  | nil => simp at h
  | cons f rest =>
    simp at h
    have hf : f ∈ List.filter (fun l => l.rel == rel) ls := by rw [hl]; simp
    rw [List.mem_filter] at hf
    have hr : f.rel = rel := by simpa using hf.2
    have : f = { target := x, rel := rel } := by cases f; simp_all
    exact this ▸ hf.1

end Owl2Verify.SemWeb.Full.ShapeTrees
