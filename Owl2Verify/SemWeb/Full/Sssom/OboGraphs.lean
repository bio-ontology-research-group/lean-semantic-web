import Owl2Verify.SemWeb.Full.Sssom.Owl
/-!
  Owl2Verify.SemWeb.Full.Sssom.OboGraphs

  OBO Graphs (geneontology/obographs, README, README-owlmapping, schema/), the secondary
  specification of this module:

  * JSON values (`J`) and the JSON Schema of `schema/obographs-schema.json` (`docST`), with a
    validator implementing the keywords the schema uses (`type`, `properties`, `items`, `enum`;
    no `required`, additional properties allowed);
  * the typed model: `GraphDocument`, `Graph`, `Node`, `Edge`, `Meta` and the property values,
    `EquivalentNodesSet`, `LogicalDefinitionAxiom`, `DomainRangeAxiom`, `PropertyChainAxiom`,
    and a decoder from JSON;
  * the documented mapping from OWL (README-owlmapping) on a small OWL axiom language, and the
    reading of edges back as OWL axioms (README: "the set of edges correspond to OWL SubClassOf
    axioms of two forms"), with a round-trip theorem and the semantics of logical definitions.

  The JSON-LD `@context` (CURIE expansion) is a parameter: identifiers are kept as written.
  Nested `meta` objects of property values are validated but not kept by the decoder.
-/

namespace Owl2Verify.SemWeb.Full.Sssom.Obo

/-! ## JSON and the JSON Schema -/

/-- A JSON value (numbers kept as text). -/
inductive J
  | null
  | bool (b : Bool)
  | num (s : String)
  | str (s : String)
  | arr (xs : List J)
  | obj (kvs : List (String × J))
  deriving Repr

/-- The schema language used by `obographs-schema.json`: `{"type": "string"}` (optionally with
`enum`), `boolean`, `array` with `items`, `object` with `properties`, an object without
properties (`@context`: anything), and the reference to the `Meta` definition. -/
inductive ST
  | str | bool | enum (vs : List String) | arr (t : ST) | obj (ps : List (String × ST)) | any | metaRef
  deriving Repr

def metaST : ST :=
  (.obj [("definition", (.obj [("pred", .str), ("val", .str), ("xrefs", (.arr .str)), ("meta", .metaRef)])), ("comments", (.arr .str)), ("subsets", (.arr .str)), ("synonyms", (.arr (.obj [("synonymType", .str), ("pred", .str), ("val", .str), ("xrefs", (.arr .str)), ("meta", .metaRef)]))), ("xrefs", (.arr (.obj [("lbl", .str), ("pred", .str), ("val", .str), ("xrefs", (.arr .str)), ("meta", .metaRef)]))), ("basicPropertyValues", (.arr (.obj [("pred", .str), ("val", .str), ("xrefs", (.arr .str)), ("meta", .metaRef)]))), ("version", .str), ("deprecated", .bool)])

def docST : ST :=
  (.obj [("@context", .any), ("meta", (.obj [("definition", (.obj [("pred", .str), ("val", .str), ("xrefs", (.arr .str)), ("meta", .metaRef)])), ("comments", (.arr .str)), ("subsets", (.arr .str)), ("synonyms", (.arr (.obj [("synonymType", .str), ("pred", .str), ("val", .str), ("xrefs", (.arr .str)), ("meta", .metaRef)]))), ("xrefs", (.arr (.obj [("lbl", .str), ("pred", .str), ("val", .str), ("xrefs", (.arr .str)), ("meta", .metaRef)]))), ("basicPropertyValues", (.arr (.obj [("pred", .str), ("val", .str), ("xrefs", (.arr .str)), ("meta", .metaRef)]))), ("version", .str), ("deprecated", .bool)])), ("graphs", (.arr (.obj [("id", .str), ("lbl", .str), ("meta", .metaRef), ("nodes", (.arr (.obj [("id", .str), ("lbl", .str), ("type", (.enum ["CLASS", "INDIVIDUAL", "PROPERTY"])), ("propertyType", (.enum ["ANNOTATION", "OBJECT", "DATA"])), ("meta", .metaRef)]))), ("edges", (.arr (.obj [("sub", .str), ("pred", .str), ("obj", .str), ("meta", .metaRef)]))), ("equivalentNodesSets", (.arr (.obj [("representativeNodeId", .str), ("nodeIds", (.arr .str)), ("meta", .metaRef)]))), ("logicalDefinitionAxioms", (.arr (.obj [("definedClassId", .str), ("genusIds", (.arr .str)), ("restrictions", (.arr (.obj [("propertyId", .str), ("fillerId", .str)]))), ("meta", .metaRef)]))), ("domainRangeAxioms", (.arr (.obj [("predicateId", .str), ("domainClassIds", (.arr .str)), ("rangeClassIds", (.arr .str)), ("allValuesFromEdges", (.arr (.obj [("sub", .str), ("pred", .str), ("obj", .str), ("meta", .metaRef)]))), ("meta", .metaRef)]))), ("propertyChainAxioms", (.arr (.obj [("predicateId", .str), ("chainPredicateIds", (.arr .str)), ("meta", .metaRef)])))])))])


/-- Resolve the `Meta` reference. -/
def resolve : ST → ST
  | .metaRef => metaST
  | t => t

def lookupST (k : String) : List (String × ST) → Option ST
  | [] => none
  | (k', t) :: r => if k == k' then some t else lookupST k r

mutual
/-- JSON Schema validation for the keywords used: a property not listed in `properties` is
allowed (no `additionalProperties: false`), and no property is required. -/
def valid (t : ST) : J → Bool
  | .null => match t with | .any => true | _ => false
  | .bool _ => match t with | .bool | .any => true | _ => false
  | .num _ => match t with | .any => true | _ => false
  | .str s => match t with | .str | .any => true | .enum vs => vs.contains s | _ => false
  | .arr xs => match t with | .arr u => validL u xs | .any => true | _ => false
  | .obj kvs => match t with | .obj ps => validKV ps kvs | .any => true | _ => false
def validL (u : ST) : List J → Bool
  | [] => true
  | x :: xs => valid (resolve u) x && validL u xs
def validKV (ps : List (String × ST)) : List (String × J) → Bool
  | [] => true
  | (k, v) :: r => (match lookupST k ps with | some t => valid (resolve t) v | none => true) && validKV ps r
end

/-- No property is required: the empty object is a valid graph document, and so is a graph
with an edge that has none of `sub`, `pred`, `obj`. -/
theorem nothing_required :
    valid docST (.obj []) = true ∧
    valid docST (.obj [("graphs", .arr [.obj [("edges", .arr [.obj []])]])]) = true := by decide +kernel

/-! ## The typed model -/

inductive NodeType | cls | individual | property
  deriving DecidableEq, Repr

inductive PropType | annotation | object | data
  deriving DecidableEq, Repr

/-- A property value (`DefinitionPropertyValue`, `SynonymPropertyValue`, `XrefPropertyValue`,
`BasicPropertyValue`: `pred`, `val`, `xrefs`, and `lbl` / `synonymType` where present). -/
structure PV where
  pred : Option String := none
  val : Option String := none
  xrefs : List String := []
  lbl : Option String := none
  synonymType : Option String := none
  deriving DecidableEq, Repr

structure Meta where
  definition : Option PV := none
  comments : List String := []
  subsets : List String := []
  xrefs : List PV := []
  synonyms : List PV := []
  basicPropertyValues : List PV := []
  version : Option String := none
  deprecated : Option Bool := none
  deriving DecidableEq, Repr

structure Node where
  id : Option String := none
  lbl : Option String := none
  type : Option NodeType := none
  propertyType : Option PropType := none
  info : Option Meta := none
  deriving DecidableEq, Repr

structure Edge where
  sub : Option String := none
  pred : Option String := none
  obj : Option String := none
  info : Option Meta := none
  deriving DecidableEq, Repr

structure EquivalentNodesSet where
  representativeNodeId : Option String := none
  nodeIds : List String := []
  info : Option Meta := none
  deriving DecidableEq, Repr

structure LogicalDefinitionAxiom where
  definedClassId : Option String := none
  genusIds : List String := []
  restrictions : List (Option String × Option String) := []
  info : Option Meta := none
  deriving DecidableEq, Repr

structure DomainRangeAxiom where
  predicateId : Option String := none
  domainClassIds : List String := []
  rangeClassIds : List String := []
  allValuesFromEdges : List Edge := []
  info : Option Meta := none
  deriving DecidableEq, Repr

structure PropertyChainAxiom where
  predicateId : Option String := none
  chainPredicateIds : List String := []
  info : Option Meta := none
  deriving DecidableEq, Repr

structure Graph where
  id : Option String := none
  lbl : Option String := none
  info : Option Meta := none
  nodes : List Node := []
  edges : List Edge := []
  equivalentNodesSets : List EquivalentNodesSet := []
  logicalDefinitionAxioms : List LogicalDefinitionAxiom := []
  domainRangeAxioms : List DomainRangeAxiom := []
  propertyChainAxioms : List PropertyChainAxiom := []
  deriving DecidableEq, Repr

structure GraphDocument where
  info : Option Meta := none
  graphs : List Graph := []
  deriving DecidableEq, Repr

/-! ## Decoding -/

def field (k : String) : List (String × J) → Option J
  | [] => none
  | (k', v) :: r => if k == k' then some v else field k r

def asStr : J → Option String | .str s => some s | _ => none
def asBool : J → Option Bool | .bool b => some b | _ => none
def asArr : J → List J | .arr xs => xs | _ => []
def asObj : J → Option (List (String × J)) | .obj kvs => some kvs | _ => none

def fStr (k : String) (o : List (String × J)) : Option String := (field k o).bind asStr
def fStrs (k : String) (o : List (String × J)) : List String :=
  ((field k o).map asArr).getD [] |>.filterMap asStr
def fObjs (k : String) (o : List (String × J)) : List (List (String × J)) :=
  ((field k o).map asArr).getD [] |>.filterMap asObj

def decPV (o : List (String × J)) : PV :=
  { pred := fStr "pred" o, val := fStr "val" o, xrefs := fStrs "xrefs" o, lbl := fStr "lbl" o,
    synonymType := fStr "synonymType" o }

def decMeta (o : List (String × J)) : Meta :=
  { definition := ((field "definition" o).bind asObj).map decPV,
    comments := fStrs "comments" o, subsets := fStrs "subsets" o,
    xrefs := (fObjs "xrefs" o).map decPV, synonyms := (fObjs "synonyms" o).map decPV,
    basicPropertyValues := (fObjs "basicPropertyValues" o).map decPV,
    version := fStr "version" o, deprecated := (field "deprecated" o).bind asBool }

def fMeta (o : List (String × J)) : Option Meta := ((field "meta" o).bind asObj).map decMeta

def decNodeType : String → Option NodeType
  | "CLASS" => some .cls | "INDIVIDUAL" => some .individual | "PROPERTY" => some .property | _ => none
def decPropType : String → Option PropType
  | "ANNOTATION" => some .annotation | "OBJECT" => some .object | "DATA" => some .data | _ => none

def decEdge (o : List (String × J)) : Edge :=
  { sub := fStr "sub" o, pred := fStr "pred" o, obj := fStr "obj" o, info := fMeta o }

def decGraph (o : List (String × J)) : Graph :=
  { id := fStr "id" o, lbl := fStr "lbl" o, info := fMeta o,
    nodes := (fObjs "nodes" o).map fun n =>
      { id := fStr "id" n, lbl := fStr "lbl" n, type := (fStr "type" n).bind decNodeType,
        propertyType := (fStr "propertyType" n).bind decPropType, info := fMeta n },
    edges := (fObjs "edges" o).map decEdge,
    equivalentNodesSets := (fObjs "equivalentNodesSets" o).map fun e =>
      { representativeNodeId := fStr "representativeNodeId" e, nodeIds := fStrs "nodeIds" e, info := fMeta e },
    logicalDefinitionAxioms := (fObjs "logicalDefinitionAxioms" o).map fun a =>
      { definedClassId := fStr "definedClassId" a, genusIds := fStrs "genusIds" a,
        restrictions := (fObjs "restrictions" a).map (fun r => (fStr "propertyId" r, fStr "fillerId" r)),
        info := fMeta a },
    domainRangeAxioms := (fObjs "domainRangeAxioms" o).map fun a =>
      { predicateId := fStr "predicateId" a, domainClassIds := fStrs "domainClassIds" a,
        rangeClassIds := fStrs "rangeClassIds" a,
        allValuesFromEdges := (fObjs "allValuesFromEdges" a).map decEdge, info := fMeta a },
    propertyChainAxioms := (fObjs "propertyChainAxioms" o).map fun a =>
      { predicateId := fStr "predicateId" a, chainPredicateIds := fStrs "chainPredicateIds" a,
        info := fMeta a } }

/-- Decode a graph document (`none` if the top level is not an object). -/
def decDoc (j : J) : Option GraphDocument :=
  (asObj j).map fun o => { info := fMeta o, graphs := (fObjs "graphs" o).map decGraph }

/-! ## The mapping from OWL (README-owlmapping) -/

/-- Class expressions of the mapping. -/
inductive OCE
  | named (c : String)
  | some (p d : String)
  | only (p d : String)
  | value (p j : String)
  deriving DecidableEq, Repr

/-- The OWL axioms the mapping covers. -/
inductive OAx
  | declare (e : String) (t : NodeType) (pt : Option PropType)
  | label (e l : String)
  | subClassOf (c : String) (d : OCE)
  /-- `C EquivalentTo G1 and ... and Gn and (P1 some D1) and ... and (Pm some Dm)`. -/
  | genusDifferentia (c : String) (gs : List String) (rs : List (String × String))
  | subPropertyOf (p q : String)
  | inverseOf (p q : String)
  | chain (p : String) (ps : List String)
  | domain (p d : String)
  | range (p r : String)
  | fact (i p j : String)
  | classAssertion (i : String) (c : OCE)
  deriving DecidableEq, Repr

/-- Options: whether to translate the two patterns marked "STATUS: UNIMPLEMETED" (value
restrictions; existential class assertions). -/
structure MapOpts where
  unimplemented : Bool := false

/-- The edge an axiom becomes, if any. -/
def axEdge (o : MapOpts) : OAx → Option Edge
  | .subClassOf c (.named d) => some { sub := c, pred := "is_a", obj := d }
  | .subClassOf c (.some p d) => some { sub := c, pred := p, obj := d }
  | .subClassOf c (.value p j) => if o.unimplemented then some { sub := c, pred := p, obj := j } else none
  | .subPropertyOf p q => some { sub := p, pred := "subPropertyOf", obj := q }
  | .inverseOf p q => some { sub := p, pred := "inverseOf", obj := q }
  | .fact i p j => some { sub := i, pred := p, obj := j }
  | .classAssertion i (.named c) => some { sub := i, pred := "type", obj := c }
  | .classAssertion i (.some p d) => if o.unimplemented then some { sub := i, pred := p, obj := d } else none
  | _ => none

/-- The node of an entity: declarations give `type` (and `propertyType`), `rdfs:label` gives
`lbl`. -/
def declKind (e : String) : OAx → Option (NodeType × Option PropType)
  | .declare e' t pt => if e' == e then some (t, pt) else none
  | _ => none

def labelOf (e : String) : OAx → Option String
  | .label e' l => if e' == e then some l else none
  | _ => none

def nodeOf (axs : List OAx) (e : String) : Node :=
  let t := axs.findSome? (declKind e)
  { id := e, lbl := axs.findSome? (labelOf e), type := t.map Prod.fst, propertyType := t.bind Prod.snd }

def ldaOf : OAx → Option LogicalDefinitionAxiom
  | .genusDifferentia c gs rs =>
    some { definedClassId := c, genusIds := gs, restrictions := rs.map (fun r => (some r.1, some r.2)) }
  | _ => none

def chainOf : OAx → Option PropertyChainAxiom
  | .chain p ps => some { predicateId := p, chainPredicateIds := ps }
  | _ => none

def declOf : OAx → Option String
  | .declare e _ _ => some e
  | _ => none

def drPropOf : OAx → Option String
  | .domain p _ | .range p _ | .subClassOf _ (.only p _) => some p
  | _ => none

def domainOf (p : String) : OAx → Option String
  | .domain p' d => if p' == p then some d else none
  | _ => none

def rangeOf (p : String) : OAx → Option String
  | .range p' r => if p' == p then some r else none
  | _ => none

def onlyEdgeOf (p : String) : OAx → Option Edge
  | .subClassOf c (.only p' d) => if p' == p then some { sub := c, pred := p, obj := d } else none
  | _ => none

/-- The graph of an ontology: "All nodes go in a nodes array object", edges, the universal
restrictions as `allValuesFromEdges` (placed, as the schema does, in the `domainRangeAxioms`
entry of the property: choice), logical definitions, property chains, domain and range
(grouped by property). -/
def fromOwl (o : MapOpts) (axs : List OAx) : Graph :=
  { nodes := (axs.filterMap declOf).map (nodeOf axs),
    edges := axs.filterMap (axEdge o),
    logicalDefinitionAxioms := axs.filterMap ldaOf,
    domainRangeAxioms := (axs.filterMap drPropOf).eraseDups.map fun (p : String) =>
      { predicateId := some p, domainClassIds := axs.filterMap (domainOf p),
        rangeClassIds := axs.filterMap (rangeOf p), allValuesFromEdges := axs.filterMap (onlyEdgeOf p) },
    propertyChainAxioms := axs.filterMap chainOf }

/-! ## Edges read as OWL axioms -/

/-- An edge as an axiom, given the type of the subject's node: `is_a` → `SubClassOf(C D)`
(or `SubPropertyOf` between properties, README: "in which case edges can also correspond to
SubPropertyOf axioms"); `subPropertyOf`, `inverseOf`; `type` → class assertion; any other
predicate → `SubClassOf(C, P some D)` for a class, a fact for an individual. -/
def edgeAx (kind : String → Option NodeType) (e : Edge) : Option OAx :=
  match e.sub, e.pred, e.obj with
  | some s, some p, some o =>
    if p == "is_a" then
      (if kind s == some .property then some (.subPropertyOf s o) else some (.subClassOf s (.named o)))
    else if p == "subPropertyOf" then some (.subPropertyOf s o)
    else if p == "inverseOf" then some (.inverseOf s o)
    else if p == "type" then some (.classAssertion s (.named o))
    else if kind s == some .individual then some (.fact s p o)
    else some (.subClassOf s (.some p o))
  | _, _, _ => none

/-- The axioms that become edges under the implemented mapping, with predicates that are not
the reserved words. -/
def edgeFragment (kind : String → Option NodeType) : OAx → Prop
  | .subClassOf c (.named _) => kind c = some .cls
  | .subClassOf c (.some p _) => kind c = some .cls ∧ p ≠ "is_a" ∧ p ≠ "subPropertyOf" ∧ p ≠ "inverseOf" ∧ p ≠ "type"
  | .subPropertyOf _ _ | .inverseOf _ _ => True
  | .fact i p _ => kind i = some .individual ∧ p ≠ "is_a" ∧ p ≠ "subPropertyOf" ∧ p ≠ "inverseOf" ∧ p ≠ "type"
  | .classAssertion _ (.named _) => True
  | _ => False

/-- Round trip: every axiom of the fragment becomes an edge that is read back as the same
axiom. -/
theorem edge_roundtrip (kind : String → Option NodeType) (a : OAx) (h : edgeFragment kind a) :
    ∃ e, axEdge {} a = some e ∧ edgeAx kind e = some a := by
  cases a with
  | subClassOf c d =>
    cases d with
    | named d => exact ⟨_, rfl, by simp_all [edgeAx, edgeFragment]⟩
    | some p d =>
      obtain ⟨hc, h1, h2, h3, h4⟩ := h
      exact ⟨_, rfl, by simp_all [edgeAx]⟩
    | only => exact h.elim
    | value => exact h.elim
  | subPropertyOf p q => exact ⟨_, rfl, by simp [edgeAx]⟩
  | inverseOf p q => exact ⟨_, rfl, by simp [edgeAx]⟩
  | fact i p j =>
    obtain ⟨hc, h1, h2, h3, h4⟩ := h
    exact ⟨_, rfl, by simp_all [edgeAx]⟩
  | classAssertion i c =>
    cases c with
    | named c => exact ⟨_, rfl, by simp [edgeAx]⟩
    | _ => exact h.elim
  | _ => exact h.elim

/-- Universal restrictions "are not added into the main graph". -/
theorem only_not_an_edge (o : MapOpts) (c p d : String) : axEdge o (.subClassOf c (.only p d)) = none := rfl

/-! ## Semantics of logical definitions -/

/-- `C ≡ G1 ⊓ ... ⊓ Gn ⊓ ∃P1.D1 ⊓ ... ⊓ ∃Pm.Dm`. -/
def LogicalDefinitionAxiom.sat (I : Interp) (c : String) (gs : List String) (rs : List (String × String)) : Prop :=
  ∀ x, I.cls c x ↔ ((∀ g ∈ gs, I.cls g x) ∧ ∀ r ∈ rs, ∃ y, I.obj r.1 x y ∧ I.cls r.2 y)

/-- A logical definition entails `C SubClassOf Gi` and `C SubClassOf Pj some Dj`: the edges that
accompany it in the examples (e.g. manus `is_a` autopod region, manus `part_of` forelimb) are
consequences. -/
theorem logical_definition_edges (I : Interp) (c : String) (gs : List String) (rs : List (String × String))
    (h : LogicalDefinitionAxiom.sat I c gs rs) :
    (∀ g ∈ gs, Ax.sat I (.subClassOf [] (.named c) (.named g))) ∧
    (∀ r ∈ rs, Ax.sat I (.subClassOf [] (.named c) (.some r.1 r.2))) := by
  constructor
  · intro g hg x hx; exact ((h x).1 hx).1 g hg
  · intro r hr x hx; exact ((h x).1 hx).2 r hr

end Owl2Verify.SemWeb.Full.Sssom.Obo
