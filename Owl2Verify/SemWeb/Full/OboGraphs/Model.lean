import Owl2Verify.SemWeb.Full.OboGraphs.Json
/-!
  Owl2Verify.SemWeb.Full.OboGraphs.Model

  OBO Graphs: the object model behind the JSON Schema ("The JSON schema is currently
  automatically derived from the object model", schema/README.md), as Lean types, with

  * `decodeDocument`: a JSON value that is valid against `schema/obographs-schema.json` read
    as a `GraphDocument` (and `encodeDocument` back to JSON);
  * the basic / expressive split of the README (`Graph.isBasic`, `Graph.toBasic`);
  * identifiers and JSON-LD contexts (README "The short forms ... are mapped to unambiguous
    PURLs using a JSON-LD context"; mapping document "URIs and Context objects"): the
    expansion is a parameter (`CurieEnv`), applied by `GraphDocument.expandIds`;
  * the placement rule for `version` (mapping document, "Meta objects").

  Every field of the schema is optional (the schema has no `required`): scalars are
  `Option`, arrays are lists, and an absent array is read as the empty list (modelling note:
  absent and empty arrays are identified, as in the reference object model, which omits empty
  lists when writing).  The JSON member `meta` is the Lean field `metaObj` (`meta` is a Lean
  keyword).
-/

namespace Owl2Verify.SemWeb.Full.OboGraphs

/-! ## Meta objects and property values (schema `Meta` and `meta:*PropertyValue`) -/

/-- Schema `meta:BasicPropertyValue` and `meta:DefinitionPropertyValue` (same members):
`pred`, `val`, `xrefs`, `meta`.  `M` is the type of nested Meta objects. -/
structure PropertyValue (M : Type) where
  pred : Option String
  val : Option String
  xrefs : List String
  metaObj : Option M
  deriving Inhabited

/-- Schema `meta:SynonymPropertyValue`: `synonymType`, `pred`, `val`, `xrefs`, `meta`. -/
structure SynonymPropertyValue (M : Type) where
  synonymType : Option String
  pred : Option String
  val : Option String
  xrefs : List String
  metaObj : Option M
  deriving Inhabited

/-- Schema `meta:XrefPropertyValue`: `lbl`, `pred`, `val`, `xrefs`, `meta`. -/
structure XrefPropertyValue (M : Type) where
  lbl : Option String
  pred : Option String
  val : Option String
  xrefs : List String
  metaObj : Option M
  deriving Inhabited

/-- Schema `Meta` (mapping document, "Meta objects": "definition: DEFINITION, subsets:
SUBSET-LIST, xrefs: XREF-LIST, synonyms: SYN-LIST, comments: COMMENT-LIST,
basicPropertyValues: BPV-LIST", plus the schema's `version` and `deprecated`). -/
inductive Meta where
  | mk (definition : Option (PropertyValue Meta)) (comments : List String)
      (subsets : List String) (synonyms : List (SynonymPropertyValue Meta))
      (xrefs : List (XrefPropertyValue Meta)) (basicPropertyValues : List (PropertyValue Meta))
      (version : Option String) (deprecated : Option Bool)
  deriving Inhabited

namespace Meta
/-- `definition` member. -/
def definition : Meta → Option (PropertyValue Meta) | mk d .. => d
/-- `comments` member. -/
def comments : Meta → List String | mk _ c .. => c
/-- `subsets` member. -/
def subsets : Meta → List String | mk _ _ s .. => s
/-- `synonyms` member. -/
def synonyms : Meta → List (SynonymPropertyValue Meta) | mk _ _ _ s .. => s
/-- `xrefs` member. -/
def xrefs : Meta → List (XrefPropertyValue Meta) | mk _ _ _ _ x .. => x
/-- `basicPropertyValues` member. -/
def basicPropertyValues : Meta → List (PropertyValue Meta) | mk _ _ _ _ _ b .. => b
/-- `version` member. -/
def version : Meta → Option String | mk _ _ _ _ _ _ v _ => v
/-- `deprecated` member. -/
def deprecated : Meta → Option Bool | mk _ _ _ _ _ _ _ d => d
/-- The Meta object with no members. -/
def empty : Meta := mk none [] [] [] [] [] none none
/-- A Meta object carries no information (the reference writer omits such objects). -/
def isEmpty (m : Meta) : Bool :=
  m.definition.isNone && m.comments.isEmpty && m.subsets.isEmpty && m.synonyms.isEmpty &&
    m.xrefs.isEmpty && m.basicPropertyValues.isEmpty && m.version.isNone &&
    m.deprecated.isNone
end Meta

/-! ## Nodes, edges, axioms, graphs, documents -/

/-- Schema Node `type` enum: "CLASS", "INDIVIDUAL", "PROPERTY". -/
inductive NodeType where
  | CLASS | INDIVIDUAL | PROPERTY
  deriving DecidableEq, Repr, Inhabited

/-- Schema Node `propertyType` enum: "ANNOTATION", "OBJECT", "DATA". -/
inductive PropertyType where
  | ANNOTATION | OBJECT | DATA
  deriving DecidableEq, Repr, Inhabited

/-- Schema `Node`: `id`, `lbl`, `type`, `propertyType`, `meta`. -/
structure Node where
  id : Option String
  lbl : Option String
  type : Option NodeType
  propertyType : Option PropertyType
  metaObj : Option Meta
  deriving Inhabited

/-- Schema `Edge`: `sub`, `pred`, `obj`, `meta`.  (The README text and its examples write the
subject member as `subj`; the schema and the example files write `sub`.  The model follows the
schema; see Observation 1.) -/
structure Edge where
  sub : Option String
  pred : Option String
  obj : Option String
  metaObj : Option Meta
  deriving Inhabited

/-- Schema `axiom:EquivalentNodesSet`: `representativeNodeId`, `nodeIds`, `meta`. -/
structure EquivalentNodesSet where
  representativeNodeId : Option String
  nodeIds : List String
  metaObj : Option Meta
  deriving Inhabited

/-- Schema `axiom:ExistentialRestrictionExpression`: `propertyId`, `fillerId`. -/
structure ExistentialRestrictionExpression where
  propertyId : Option String
  fillerId : Option String
  deriving Inhabited, DecidableEq

/-- Schema `axiom:LogicalDefinitionAxiom`: `definedClassId`, `genusIds`, `restrictions`,
`meta`. -/
structure LogicalDefinitionAxiom where
  definedClassId : Option String
  genusIds : List String
  restrictions : List ExistentialRestrictionExpression
  metaObj : Option Meta
  deriving Inhabited

/-- Schema `axiom:DomainRangeAxiom`: `predicateId`, `domainClassIds`, `rangeClassIds`,
`allValuesFromEdges`, `meta`. -/
structure DomainRangeAxiom where
  predicateId : Option String
  domainClassIds : List String
  rangeClassIds : List String
  allValuesFromEdges : List Edge
  metaObj : Option Meta
  deriving Inhabited

/-- Schema `axiom:PropertyChainAxiom`: `predicateId`, `chainPredicateIds`, `meta`. -/
structure PropertyChainAxiom where
  predicateId : Option String
  chainPredicateIds : List String
  metaObj : Option Meta
  deriving Inhabited

/-- Schema `Graph`: `id`, `lbl`, `meta`, `nodes`, `edges`, `equivalentNodesSets`,
`logicalDefinitionAxioms`, `domainRangeAxioms`, `propertyChainAxioms`.  The extra field
`context` holds a graph-level `"@context"` member: the mapping document allows a context "at
the level of ... an individual graph", which the schema does not list but, having no
`additionalProperties`, does not forbid (Observation 4). -/
structure Graph where
  id : Option String
  lbl : Option String
  metaObj : Option Meta
  nodes : List Node
  edges : List Edge
  equivalentNodesSets : List EquivalentNodesSet
  logicalDefinitionAxioms : List LogicalDefinitionAxiom
  domainRangeAxioms : List DomainRangeAxiom
  propertyChainAxioms : List PropertyChainAxiom
  context : Option Json
  deriving Inhabited

/-- Schema `GraphDocument`: `@context`, `meta`, `graphs` (README, comparison with
BBOP-Graphs: "in obographs a `GraphDocument` is a holder for multiple graphs"). -/
structure GraphDocument where
  context : Option Json
  metaObj : Option Meta
  graphs : List Graph
  deriving Inhabited

/-- The empty graph. -/
def Graph.empty : Graph := ⟨none, none, none, [], [], [], [], [], [], none⟩

/-! ## Decoding JSON (members read by the schema's names) -/

/-- String member. -/
def jStr (j : Json) (k : String) : Option String :=
  match j.get? k with | some (.str s) => some s | _ => none

/-- Boolean member. -/
def jBool (j : Json) (k : String) : Option Bool :=
  match j.get? k with | some (.bool b) => some b | _ => none

/-- Array member (absent or not an array: empty). -/
def jArr (j : Json) (k : String) : List Json :=
  match j.get? k with | some (.arr xs) => xs | _ => []

/-- Array-of-strings member; non-string elements are skipped (they do not occur in valid
instances). -/
def jStrs (j : Json) (k : String) : List String :=
  (jArr j k).filterMap (fun x => match x with | .str s => some s | _ => none)

/-- Object member. -/
def jObj (j : Json) (k : String) : Option Json :=
  match j.get? k with | some o@(.obj _) => some o | _ => none

/-- Decode a Meta object; the fuel bounds the nesting of Meta inside property values
(modelling note).  On fuel exhaustion nested Meta objects are dropped. -/
def decodeMeta : Nat → Json → Meta
  | 0, _ => Meta.empty
  | n + 1, j =>
    let sub (x : Json) : Option Meta := (jObj x "meta").map (decodeMeta n)
    let pv (x : Json) : PropertyValue Meta :=
      ⟨jStr x "pred", jStr x "val", jStrs x "xrefs", sub x⟩
    Meta.mk ((jObj j "definition").map pv) (jStrs j "comments") (jStrs j "subsets")
      ((jArr j "synonyms").map (fun x =>
        ⟨jStr x "synonymType", jStr x "pred", jStr x "val", jStrs x "xrefs", sub x⟩))
      ((jArr j "xrefs").map (fun x =>
        ⟨jStr x "lbl", jStr x "pred", jStr x "val", jStrs x "xrefs", sub x⟩))
      ((jArr j "basicPropertyValues").map pv) (jStr j "version") (jBool j "deprecated")

/-- Fuel for Meta nesting when decoding. -/
def metaFuel : Nat := 8

/-- Optional `meta` member. -/
def jMeta (j : Json) : Option Meta := (jObj j "meta").map (decodeMeta metaFuel)

/-- Node `type` string to the enum. -/
def NodeType.ofString : String → Option NodeType
  | "CLASS" => some .CLASS | "INDIVIDUAL" => some .INDIVIDUAL | "PROPERTY" => some .PROPERTY
  | _ => none

/-- Node `propertyType` string to the enum. -/
def PropertyType.ofString : String → Option PropertyType
  | "ANNOTATION" => some .ANNOTATION | "OBJECT" => some .OBJECT | "DATA" => some .DATA
  | _ => none

/-- Decode a Node. -/
def decodeNode (j : Json) : Node :=
  ⟨jStr j "id", jStr j "lbl", (jStr j "type").bind NodeType.ofString,
   (jStr j "propertyType").bind PropertyType.ofString, jMeta j⟩

/-- Decode an Edge (subject member `sub`, as in the schema). -/
def decodeEdge (j : Json) : Edge := ⟨jStr j "sub", jStr j "pred", jStr j "obj", jMeta j⟩

/-- Decode a Graph. -/
def decodeGraph (j : Json) : Graph :=
  { id := jStr j "id", lbl := jStr j "lbl", metaObj := jMeta j
    nodes := (jArr j "nodes").map decodeNode
    edges := (jArr j "edges").map decodeEdge
    equivalentNodesSets := (jArr j "equivalentNodesSets").map (fun x =>
      ⟨jStr x "representativeNodeId", jStrs x "nodeIds", jMeta x⟩)
    logicalDefinitionAxioms := (jArr j "logicalDefinitionAxioms").map (fun x =>
      ⟨jStr x "definedClassId", jStrs x "genusIds",
       (jArr x "restrictions").map (fun r => ⟨jStr r "propertyId", jStr r "fillerId"⟩),
       jMeta x⟩)
    domainRangeAxioms := (jArr j "domainRangeAxioms").map (fun x =>
      ⟨jStr x "predicateId", jStrs x "domainClassIds", jStrs x "rangeClassIds",
       (jArr x "allValuesFromEdges").map decodeEdge, jMeta x⟩)
    propertyChainAxioms := (jArr j "propertyChainAxioms").map (fun x =>
      ⟨jStr x "predicateId", jStrs x "chainPredicateIds", jMeta x⟩)
    context := jObj j "@context" }

/-- Read a JSON value as a GraphDocument: only values valid against the main schema are
accepted. -/
def decodeDocument (j : Json) : Option GraphDocument :=
  if validDocument j then
    some ⟨jObj j "@context", jMeta j, (jArr j "graphs").map decodeGraph⟩
  else none

/-- Read a YAML text (through the YAML reader parameter) as a GraphDocument. -/
def decodeYamlDocument (y : YamlReader) (t : String) : Option GraphDocument :=
  (y.read t).bind decodeDocument

/-! ## Encoding to JSON (absent and empty members omitted, as the reference writer does) -/

/-- Optional string member. -/
def eStr (k : String) : Option String → List (String × Json)
  | some s => [(k, .str s)] | none => []

/-- String array member, omitted when empty. -/
def eStrs (k : String) (xs : List String) : List (String × Json) :=
  if xs.isEmpty then [] else [(k, .arr (xs.map .str))]

/-- Array member, omitted when empty. -/
def eArr (k : String) (xs : List Json) : List (String × Json) :=
  if xs.isEmpty then [] else [(k, .arr xs)]

/-- Encode a Meta object (fuel bounds nesting). -/
def encodeMeta : Nat → Meta → Json
  | 0, _ => .obj []
  | n + 1, m =>
    let sub : Option Meta → List (String × Json)
      | some x => [("meta", encodeMeta n x)] | none => []
    let pv (p : PropertyValue Meta) : Json :=
      .obj (eStr "pred" p.pred ++ eStr "val" p.val ++ eStrs "xrefs" p.xrefs ++ sub p.metaObj)
    .obj ((match m.definition with | some d => [("definition", pv d)] | none => []) ++
      eStrs "comments" m.comments ++ eStrs "subsets" m.subsets ++
      eArr "synonyms" (m.synonyms.map (fun s => .obj (eStr "synonymType" s.synonymType ++
        eStr "pred" s.pred ++ eStr "val" s.val ++ eStrs "xrefs" s.xrefs ++ sub s.metaObj))) ++
      eArr "xrefs" (m.xrefs.map (fun x => .obj (eStr "lbl" x.lbl ++ eStr "pred" x.pred ++
        eStr "val" x.val ++ eStrs "xrefs" x.xrefs ++ sub x.metaObj))) ++
      eArr "basicPropertyValues" (m.basicPropertyValues.map pv) ++
      eStr "version" m.version ++
      (match m.deprecated with | some b => [("deprecated", .bool b)] | none => []))

/-- Optional `meta` member. -/
def eMeta : Option Meta → List (String × Json)
  | some m => [("meta", encodeMeta metaFuel m)] | none => []

/-- Node type to its string. -/
def NodeType.toString : NodeType → String
  | .CLASS => "CLASS" | .INDIVIDUAL => "INDIVIDUAL" | .PROPERTY => "PROPERTY"

/-- Property type to its string. -/
def PropertyType.toString : PropertyType → String
  | .ANNOTATION => "ANNOTATION" | .OBJECT => "OBJECT" | .DATA => "DATA"

/-- Encode a Node. -/
def encodeNode (n : Node) : Json :=
  .obj (eStr "id" n.id ++ eStr "lbl" n.lbl ++ eStr "type" (n.type.map NodeType.toString) ++
    eStr "propertyType" (n.propertyType.map PropertyType.toString) ++ eMeta n.metaObj)

/-- Encode an Edge. -/
def encodeEdge (e : Edge) : Json :=
  .obj (eStr "sub" e.sub ++ eStr "pred" e.pred ++ eStr "obj" e.obj ++ eMeta e.metaObj)

/-- Encode a Graph. -/
def encodeGraph (g : Graph) : Json :=
  .obj ((match g.context with | some c => [("@context", c)] | none => []) ++
    eStr "id" g.id ++ eStr "lbl" g.lbl ++ eMeta g.metaObj ++
    eArr "nodes" (g.nodes.map encodeNode) ++ eArr "edges" (g.edges.map encodeEdge) ++
    eArr "equivalentNodesSets" (g.equivalentNodesSets.map (fun s =>
      .obj (eStr "representativeNodeId" s.representativeNodeId ++ eStrs "nodeIds" s.nodeIds ++
        eMeta s.metaObj))) ++
    eArr "logicalDefinitionAxioms" (g.logicalDefinitionAxioms.map (fun a =>
      .obj (eStr "definedClassId" a.definedClassId ++ eStrs "genusIds" a.genusIds ++
        eArr "restrictions" (a.restrictions.map (fun r =>
          .obj (eStr "propertyId" r.propertyId ++ eStr "fillerId" r.fillerId))) ++
        eMeta a.metaObj))) ++
    eArr "domainRangeAxioms" (g.domainRangeAxioms.map (fun a =>
      .obj (eStr "predicateId" a.predicateId ++ eStrs "domainClassIds" a.domainClassIds ++
        eStrs "rangeClassIds" a.rangeClassIds ++
        eArr "allValuesFromEdges" (a.allValuesFromEdges.map encodeEdge) ++ eMeta a.metaObj))) ++
    eArr "propertyChainAxioms" (g.propertyChainAxioms.map (fun a =>
      .obj (eStr "predicateId" a.predicateId ++ eStrs "chainPredicateIds" a.chainPredicateIds ++
        eMeta a.metaObj))))

/-- Encode a GraphDocument. -/
def encodeDocument (d : GraphDocument) : Json :=
  .obj ((match d.context with | some c => [("@context", c)] | none => []) ++
    eMeta d.metaObj ++ [("graphs", .arr (d.graphs.map encodeGraph))])

/-! ## Basic and expressive OBO Graphs (README, "Overview", "Basic OBO Graphs",
"Expressive OBO Graphs"; schema/README.md) -/

/-- README: "A __basic__ level ... essentially a cytoscape-like nodes and edges model".  A
graph is basic when it uses none of the expressive members. -/
def Graph.isBasic (g : Graph) : Bool :=
  g.equivalentNodesSets.isEmpty && g.logicalDefinitionAxioms.isEmpty &&
    g.domainRangeAxioms.isEmpty && g.propertyChainAxioms.isEmpty

/-- schema/README.md: "For Basic OBO Graphs, all properties under "graphs" can be ignored,
except for: nodes, edges".  The basic view keeps exactly `nodes` and `edges`. -/
def Graph.toBasic (g : Graph) : Graph :=
  { Graph.empty with nodes := g.nodes, edges := g.edges }

theorem Graph.toBasic_isBasic (g : Graph) : g.toBasic.isBasic = true := rfl

theorem Graph.toBasic_idem (g : Graph) : g.toBasic.toBasic = g.toBasic := rfl

theorem Graph.toBasic_nodes (g : Graph) : g.toBasic.nodes = g.nodes := rfl

theorem Graph.toBasic_edges (g : Graph) : g.toBasic.edges = g.edges := rfl

/-! ## Identifiers and contexts (README; mapping document "URIs and Context objects") -/

/-- The four edge predicates the mapping document writes as bare words (`is_a`,
`subPropertyOf`, `inverseOf`, `type`).  They are kept as written by `expandIds` (choice:
the documents give no context entry for them, and the example files keep them unexpanded;
Observation 5). -/
def builtinPreds : List String := ["is_a", "subPropertyOf", "inverseOf", "type"]

/-- Mapping document: "Every identifier in an OBO Graph is iterpreted as a URI. At the
JSON/YAML level, these may be compacted URIs. The expansion to a full URI is specified via a
JSON-LD context object."  JSON-LD context processing and IRI compaction are delegated: the
expansion of a (possibly compact) identifier under an optional context is a parameter.  The
property JSON-LD guarantees and the translation uses: with no context, nothing changes. -/
structure CurieEnv where
  expand : Option Json → String → String
  expand_none : ∀ s, expand none s = s

/-- Mapping document: "Context objects may be at the level of the graph document or an
individual graph."  Choice: a graph's own context, when present, is used instead of the
document's (the text does not say how the two combine; Observation 4). -/
def effectiveContext (d : GraphDocument) (g : Graph) : Option Json :=
  match g.context with | some c => some c | none => d.context

/-- Expand the identifier members of a graph: graph `id`, node `id`, edge `sub`/`pred`/`obj`
(except the built-in predicates), and every `*Id` / `*Ids` member of the axioms.  Strings in
Meta objects (xrefs, subsets, property values) are left as written (simplified: the documents
do not say which of them are identifiers; the README's own example keeps xrefs as CURIEs
such as "GOC:jl" next to subset IRIs). -/
def Graph.expandIds (env : CurieEnv) (ctx : Option Json) (g : Graph) : Graph :=
  let x := env.expand ctx
  let xp (p : String) : String := if builtinPreds.contains p then p else x p
  let xe (e : Edge) : Edge := { e with sub := e.sub.map x, pred := e.pred.map xp,
                                       obj := e.obj.map x }
  { g with
    id := g.id.map x
    nodes := g.nodes.map (fun n => { n with id := n.id.map x })
    edges := g.edges.map xe
    equivalentNodesSets := g.equivalentNodesSets.map (fun s =>
      { s with representativeNodeId := s.representativeNodeId.map x, nodeIds := s.nodeIds.map x })
    logicalDefinitionAxioms := g.logicalDefinitionAxioms.map (fun a =>
      { a with definedClassId := a.definedClassId.map x, genusIds := a.genusIds.map x
               restrictions := a.restrictions.map (fun r =>
                 ⟨r.propertyId.map x, r.fillerId.map x⟩) })
    domainRangeAxioms := g.domainRangeAxioms.map (fun a =>
      { a with predicateId := a.predicateId.map x, domainClassIds := a.domainClassIds.map x
               rangeClassIds := a.rangeClassIds.map x
               allValuesFromEdges := a.allValuesFromEdges.map xe })
    propertyChainAxioms := g.propertyChainAxioms.map (fun a =>
      { a with predicateId := a.predicateId.map x,
               chainPredicateIds := a.chainPredicateIds.map x }) }

/-- Expand every graph of a document under its effective context. -/
def GraphDocument.expandIds (env : CurieEnv) (d : GraphDocument) : GraphDocument :=
  { d with graphs := d.graphs.map (fun g => g.expandIds env (effectiveContext d g)) }

/-! ## Placement of `version` (mapping document, "Meta objects") -/

/-- Mapping document: "If the meta object is at the level of a Graph (Ontology) then it may
optionally have a version field, correspondig to the owl versionIRI".  Read as a restriction
(choice; the schema allows `version` in every Meta object): no Meta object other than a
graph's own carries a `version`.  Checked on the document, node, edge and axiom Meta objects
(simplified: Meta objects nested inside property values are not inspected). -/
def GraphDocument.versionOnlyInGraphMeta (d : GraphDocument) : Bool :=
  let ok (m : Option Meta) : Bool := match m with | some m => m.version.isNone | none => true
  ok d.metaObj && d.graphs.all (fun g =>
    g.nodes.all (fun n => ok n.metaObj) && g.edges.all (fun e => ok e.metaObj) &&
    g.equivalentNodesSets.all (fun s => ok s.metaObj) &&
    g.logicalDefinitionAxioms.all (fun a => ok a.metaObj) &&
    g.domainRangeAxioms.all (fun a => ok a.metaObj && a.allValuesFromEdges.all (fun e => ok e.metaObj)) &&
    g.propertyChainAxioms.all (fun a => ok a.metaObj))

end Owl2Verify.SemWeb.Full.OboGraphs
