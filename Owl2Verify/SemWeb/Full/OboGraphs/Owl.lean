import Owl2Verify.SemWeb.Full.OboGraphs.Model
/-!
  Owl2Verify.SemWeb.Full.OboGraphs.Owl

  OBO Graphs: the mapping from OWL (README-owlmapping.md, "This document defines the mapping
  between OWL and OBOGraphs") and the reading of a graph back as OWL axioms (README: "Formally,
  the set of edges correspond to OWL SubClassOf axioms of two forms").

  * A small OWL 2 fragment with exactly the constructs the mapping document names, plus
    catch-all constructors for everything else (local copy; the OWL modules of this library are
    not imported).  Its direct semantics (`Interp`, `CE.sem`, `Axiom.sat`) is the usual one.
  * The annotation vocabulary that sorts OWL annotations into the members of a Meta object is a
    parameter (`Vocab`); the mapping document delegates it ("See the OBO-Syntax spec for
    details").  `oboVocab` is the OBO 1.4 correspondence (labels, definitions, xrefs, subsets,
    comments, the four synonym scopes, deprecation).
  * `fromOwl`: one function per rule of the mapping document, assembled into a graph plus the
    list of axioms the mapping leaves untranslated.
  * `Graph.axioms`: the OWL reading of a graph (edges by predicate and node types, logical
    definitions, equivalent node sets, domain / range axioms, all-values-from edges, property
    chains).

  The theorems relating the two directions are in `OboGraphs.Proofs`.
-/

namespace Owl2Verify.SemWeb.Full.OboGraphs

/-! ## An OWL 2 fragment -/

/-- Object property expressions: a named property or the inverse of one. -/
inductive OPE where
  | named (p : String)
  | inv (p : String)
  deriving DecidableEq, Repr, Inhabited

/-- Class expressions: the ones the mapping document uses (named class, `P some D`,
`P only D`, `P value J`, `and`), and `other` for every other OWL class expression (unions,
complements, cardinality and data restrictions, ...), which the mapping never translates. -/
inductive CE where
  | cls (c : String)
  | some (p : OPE) (d : CE)
  | all (p : OPE) (d : CE)
  | hasValue (p : OPE) (i : String)
  | inter (xs : List CE)
  | other (tag : String)
  deriving Inhabited

/-- Entity kinds of OWL declarations. -/
inductive EntityKind where
  | Class | ObjectProperty | DataProperty | AnnotationProperty | NamedIndividual
  deriving DecidableEq, Repr, Inhabited

/-- An annotation (property, value) with the annotations on it (one level; enough for the OBO
patterns of the mapping document: xrefs on a definition or a synonym, the synonym type;
modelling note).  Values are strings: literal and IRI values are not distinguished. -/
structure Annotation where
  prop : String
  value : String
  sub : List (String × String)
  deriving Inhabited

/-- OWL axioms of the fragment.  `other` stands for every axiom type the mapping document does
not name; `negativeObjectPropertyAssertion` is listed because the document names it as TODO. -/
inductive Axiom where
  | declaration (k : EntityKind) (e : String)
  | subClassOf (c d : CE) (anns : List Annotation)
  | equivalentClasses (xs : List CE) (anns : List Annotation)
  | subObjectPropertyOf (p q : OPE) (anns : List Annotation)
  | inverseObjectProperties (p q : OPE) (anns : List Annotation)
  | subPropertyChainOf (chain : List OPE) (sup : OPE) (anns : List Annotation)
  | objectPropertyDomain (p : OPE) (c : CE) (anns : List Annotation)
  | objectPropertyRange (p : OPE) (c : CE) (anns : List Annotation)
  | objectPropertyAssertion (p : OPE) (i j : String) (anns : List Annotation)
  | negativeObjectPropertyAssertion (p : OPE) (i j : String) (anns : List Annotation)
  | classAssertion (c : CE) (i : String) (anns : List Annotation)
  | annotationAssertion (subject : String) (a : Annotation)
  | other (tag : String)
  deriving Inhabited

/-- An ontology: IRI, version IRI, ontology annotations, axioms. -/
structure Ontology where
  iri : Option String
  versionIRI : Option String
  annotations : List Annotation
  axioms : List Axiom
  deriving Inhabited

/-! ## Direct semantics of the fragment -/

/-- An interpretation: a domain, class and property extensions, individuals, and the meaning
of the catch-all class expressions and axioms (parameters). -/
structure Interp where
  Δ : Type
  cls : String → Δ → Prop
  role : String → Δ → Δ → Prop
  ind : String → Δ
  otherCE : String → Δ → Prop
  otherAx : String → Prop

/-- Extension of an object property expression. -/
def OPE.sem (I : Interp) : OPE → I.Δ → I.Δ → Prop
  | .named p, x, y => I.role p x y
  | .inv p, x, y => I.role p y x

mutual
/-- Extension of a class expression. -/
def CE.sem (I : Interp) : CE → I.Δ → Prop
  | .cls c, x => I.cls c x
  | .some p d, x => ∃ y, p.sem I x y ∧ d.sem I y
  | .all p d, x => ∀ y, p.sem I x y → d.sem I y
  | .hasValue p i, x => p.sem I x (I.ind i)
  | .inter xs, x => CE.semAll I xs x
  | .other t, x => I.otherCE t x
/-- All class expressions of a list hold. -/
def CE.semAll (I : Interp) : List CE → I.Δ → Prop
  | [], _ => True
  | c :: cs, x => c.sem I x ∧ CE.semAll I cs x
end

theorem CE.semAll_iff (I : Interp) (xs : List CE) (x : I.Δ) :
    CE.semAll I xs x ↔ ∀ c ∈ xs, c.sem I x := by
  induction xs with
  | nil => simp [CE.semAll]
  | cons c cs ih => simp [CE.semAll, ih]

/-- A chain of property expressions links `x` to `y`. -/
def chainSem (I : Interp) : List OPE → I.Δ → I.Δ → Prop
  | [], x, y => x = y
  | p :: ps, x, y => ∃ z, p.sem I x z ∧ chainSem I ps z y

/-- Satisfaction of an axiom (OWL 2 Direct Semantics, restricted to the fragment).
Declarations and annotation assertions have no logical content. -/
def Axiom.sat (I : Interp) : Axiom → Prop
  | .declaration _ _ => True
  | .subClassOf c d _ => ∀ x, c.sem I x → d.sem I x
  | .equivalentClasses xs _ => ∀ a ∈ xs, ∀ b ∈ xs, ∀ x, a.sem I x ↔ b.sem I x
  | .subObjectPropertyOf p q _ => ∀ x y, p.sem I x y → q.sem I x y
  | .inverseObjectProperties p q _ => ∀ x y, p.sem I x y ↔ q.sem I y x
  | .subPropertyChainOf ps q _ => ∀ x y, chainSem I ps x y → q.sem I x y
  | .objectPropertyDomain p c _ => ∀ x y, p.sem I x y → c.sem I x
  | .objectPropertyRange p c _ => ∀ x y, p.sem I x y → c.sem I y
  | .objectPropertyAssertion p i j _ => p.sem I (I.ind i) (I.ind j)
  | .negativeObjectPropertyAssertion p i j _ => ¬ p.sem I (I.ind i) (I.ind j)
  | .classAssertion c i _ => c.sem I (I.ind i)
  | .annotationAssertion _ _ => True
  | .other t => I.otherAx t

/-- A model of an ontology. -/
def Ontology.sat (I : Interp) (o : Ontology) : Prop := ∀ ax ∈ o.axioms, ax.sat I

/-! ## The annotation vocabulary (mapping document, "Meta objects", "Synonym Meta objects") -/

/-- OBO synonym scopes ("SCOPE (e.g. EXACT, NARROW, ...)"). -/
inductive SynonymScope where
  | EXACT | NARROW | BROAD | RELATED
  deriving DecidableEq, Repr, Inhabited

/-- The member of a Meta object (or of a node) an annotation property feeds. -/
inductive AnnKind where
  | label | definition | xref | subset | comment | synonym (s : SynonymScope) | synonymType
  | deprecated | other
  deriving DecidableEq, Repr, Inhabited

/-- Mapping document, "Meta objects": "See the OBO-Syntax spec for details".  The sorting of
annotation properties into Meta members is delegated; it is a parameter. -/
structure Vocab where
  kind : String → AnnKind

/-- oboInOwl namespace. -/
def oboInOwl (s : String) : String := "http://www.geneontology.org/formats/oboInOwl#" ++ s

/-- The OBO 1.4 correspondence (OBO syntax and semantics, 5.x; local copy, the OboFormat module
is not imported): `rdfs:label` (name), `IAO:0000115` (def), `oboInOwl:hasDbXref` (xref),
`oboInOwl:inSubset` (subset), `rdfs:comment` (comment), `oboInOwl:has{Exact,Narrow,Broad,
Related}Synonym` (synonym), `oboInOwl:hasSynonymType`, `owl:deprecated` (is_obsolete). -/
def oboVocab : Vocab where
  kind p :=
    if p = "http://www.w3.org/2000/01/rdf-schema#label" then .label
    else if p = "http://purl.obolibrary.org/obo/IAO_0000115" then .definition
    else if p = oboInOwl "hasDbXref" then .xref
    else if p = oboInOwl "inSubset" then .subset
    else if p = "http://www.w3.org/2000/01/rdf-schema#comment" then .comment
    else if p = oboInOwl "hasExactSynonym" then .synonym .EXACT
    else if p = oboInOwl "hasNarrowSynonym" then .synonym .NARROW
    else if p = oboInOwl "hasBroadSynonym" then .synonym .BROAD
    else if p = oboInOwl "hasRelatedSynonym" then .synonym .RELATED
    else if p = oboInOwl "hasSynonymType" then .synonymType
    else if p = "http://www.w3.org/2002/07/owl#deprecated" then .deprecated
    else .other

/-- Mapping document, "Synonym Meta objects": "the mapping between SCOPE (e.g. EXACT, NARROW,
...) and PRED is defined by the OBO to OWL annotation vocabulary translation" (OBO syntax 5.8).
`pred` is written with the local name, as in the document's example (`pred:
"hasExactSynonym"`; Observation 9). -/
def SynonymScope.pred : SynonymScope → String
  | .EXACT => "hasExactSynonym" | .NARROW => "hasNarrowSynonym"
  | .BROAD => "hasBroadSynonym" | .RELATED => "hasRelatedSynonym"

/-- The OWL annotation property of a scope (OBO syntax 5.8). -/
def SynonymScope.iri (s : SynonymScope) : String := oboInOwl s.pred

/-! ## Meta objects from annotations (mapping document, "Meta objects") -/

/-- Values of sub-annotations of a given kind. -/
def subOfKind (V : Vocab) (k : AnnKind) (sub : List (String × String)) : List String :=
  sub.filterMap (fun p => if V.kind p.1 = k then some p.2 else none)

/-- Mapping document: "Each element Meta object corresponds to an Annotation in OWL".  The
Meta object built from a list of annotations: the first definition (with the xrefs annotated
on it), comments, subsets, synonyms (scope as `pred`, xrefs and synonym type from the
sub-annotations), xrefs, `deprecated` when an `owl:deprecated` annotation has value "true",
and every other annotation as a basic property value.  Labels are kept out when `dropLabel`
(nodes carry them in `lbl`).  `version` is the ontology's version IRI (graph level only). -/
def metaOfAnns (V : Vocab) (dropLabel : Bool) (version : Option String)
    (anns : List Annotation) : Meta :=
  Meta.mk
    ((anns.find? (fun a => V.kind a.prop = .definition)).map (fun a =>
      ⟨none, some a.value, subOfKind V .xref a.sub, none⟩))
    (anns.filterMap (fun a => if V.kind a.prop = .comment then some a.value else none))
    (anns.filterMap (fun a => if V.kind a.prop = .subset then some a.value else none))
    (anns.filterMap (fun a => match V.kind a.prop with
      | .synonym s => some ⟨(subOfKind V .synonymType a.sub).head?, some s.pred, some a.value,
                            subOfKind V .xref a.sub, none⟩
      | _ => none))
    (anns.filterMap (fun a =>
      if V.kind a.prop = .xref then some ⟨none, none, some a.value, [], none⟩ else none))
    (anns.filterMap (fun a => match V.kind a.prop with
      | .other => some ⟨some a.prop, some a.value, [], none⟩
      | .label => if dropLabel then none else some ⟨some a.prop, some a.value, [], none⟩
      | _ => none))
    version
    (if anns.any (fun a => V.kind a.prop = .deprecated && a.value = "true") then some true
     else none)

/-- An optional Meta object: absent when empty (the reference writer omits empty objects). -/
def optMeta (m : Meta) : Option Meta := if m.isEmpty then none else some m

/-- Mapping document, "Synonym Meta objects": the OBO clause
`synonym: "VAL" SCOPE [XREF1, ..., XREFn]` (with optional synonym type). -/
structure OboSynonym where
  val : String
  scope : SynonymScope
  synonymType : Option String
  xrefs : List String

/-- "We translate to: synonyms: - pred: "PRED" val: "VAL" xrefs: [XREF1, ..., XREFn]". -/
def OboSynonym.toPV (s : OboSynonym) : SynonymPropertyValue Meta :=
  ⟨s.synonymType, some s.scope.pred, some s.val, s.xrefs, none⟩

/-- The OWL annotation an OBO synonym clause stands for (OBO syntax 5.8: the scope property,
with `hasDbXref` and `hasSynonymType` annotations on it). -/
def OboSynonym.toAnnotation (s : OboSynonym) : Annotation :=
  ⟨s.scope.iri, s.val,
   (match s.synonymType with | some t => [(oboInOwl "hasSynonymType", t)] | none => []) ++
     s.xrefs.map (fun x => (oboInOwl "hasDbXref", x))⟩

/-! ## The mapping rules (README-owlmapping.md) -/

/-- Configuration of choices the documents leave open. -/
structure Config where
  /-- Choice of `representativeNodeId` for an equivalence set (README, "Expressive OBO
  Graphs"; no rule is given; the reference converter leaves it unset). -/
  representative : List String → Option String
  /-- Whether to apply the two rules marked "STATUS: UNIMPLEMETED" (value restrictions and
  existential class assertions as edges).  They are part of the specified mapping, so the
  default is `true`. -/
  unimplementedRules : Bool

/-- Default configuration: first node as representative, all specified rules applied. -/
def defaultConfig : Config := ⟨List.head?, true⟩

/-- Name of a named object property expression. -/
def OPE.name? : OPE → Option String
  | .named p => some p | .inv _ => none

/-- Name of a named class expression. -/
def CE.name? : CE → Option String
  | .cls c => Option.some c | _ => none

/-- Edges (mapping document, "Edges", "RBox Axioms", "ABox Axioms"):
* `Class: C SubClassOf: D` ⟹ `subj: C, pred: is_a, obj: D`;
* `Class: C SubClassOf: P some D` ⟹ `subj: C, pred: P, obj: D`;
* `Class: C SubClassOf: P value J` ⟹ `subj: C, pred: P, obj: J` (UNIMPLEMETED in the
  reference converter; applied when `cfg.unimplementedRules`);
* `ObjectProperty: P SubPropertyOf: Q` ⟹ `subj: P, pred: subPropertyOf, obj: Q`;
* `ObjectProperty: P InverseOf: Q` ⟹ `subj: P, pred: inverseOf, obj: Q`;
* `Individual: I Facts: P J` ⟹ `subj: I, pred: P, obj: J`;
* `Individual: I Types: C` ⟹ `subj: I, pred: type, obj: C`;
* `Individual: I Types: P some D` ⟹ `subj: I, pred: P, obj: D` (UNIMPLEMETED, as above).
Properties and fillers must be named (the document's variables "refer to named entities").
Axiom annotations become the edge's Meta object (mapping document: for edges "the Meta object
corresponds to _reification_"). -/
def edgeOf (V : Vocab) (cfg : Config) : Axiom → Option Edge
  | .subClassOf (.cls c) (.cls d) anns =>
      some ⟨some c, some "is_a", some d, optMeta (metaOfAnns V false none anns)⟩
  | .subClassOf (.cls c) (.some (.named p) (.cls d)) anns =>
      some ⟨some c, some p, some d, optMeta (metaOfAnns V false none anns)⟩
  | .subClassOf (.cls c) (.hasValue (.named p) j) anns =>
      if cfg.unimplementedRules then
        some ⟨some c, some p, some j, optMeta (metaOfAnns V false none anns)⟩
      else none
  | .subObjectPropertyOf (.named p) (.named q) anns =>
      some ⟨some p, some "subPropertyOf", some q, optMeta (metaOfAnns V false none anns)⟩
  | .inverseObjectProperties (.named p) (.named q) anns =>
      some ⟨some p, some "inverseOf", some q, optMeta (metaOfAnns V false none anns)⟩
  | .objectPropertyAssertion (.named p) i j anns =>
      some ⟨some i, some p, some j, optMeta (metaOfAnns V false none anns)⟩
  | .classAssertion (.cls c) i anns =>
      some ⟨some i, some "type", some c, optMeta (metaOfAnns V false none anns)⟩
  | .classAssertion (.some (.named p) (.cls d)) i anns =>
      if cfg.unimplementedRules then
        some ⟨some i, some p, some d, optMeta (metaOfAnns V false none anns)⟩
      else none
  | _ => none

/-- Mapping document, "Handling of universal (all values from) axioms": `Class: C SubClassOf:
P only D` ⟹ an `allValuesFromEdges` entry `sub: C, pred: P, obj: D`, kept out of the main
`edges` ("These do not pollute the main edges list").  Placement: in the DomainRangeAxiom of
`P`, the only place the schema has `allValuesFromEdges` (Observation 3).  The result pairs the
property with the edge. -/
def avfOf (V : Vocab) : Axiom → Option (String × Edge)
  | .subClassOf (.cls c) (.all (.named p) (.cls d)) anns =>
      some (p, ⟨some c, some p, some d, optMeta (metaOfAnns V false none anns)⟩)
  | _ => none

/-- Mapping document, "Domain and Range Axioms": `ObjectProperty: P Domain: D` contributes `D`
to `domainClassIds` of `P` (named `P` and `D`). -/
def domainOf : Axiom → Option (String × String)
  | .objectPropertyDomain (.named p) (.cls d) _ => some (p, d)
  | _ => none

/-- Mapping document, "Domain and Range Axioms": `ObjectProperty: P Range: R` contributes `R`
to `rangeClassIds` of `P`. -/
def rangeOf : Axiom → Option (String × String)
  | .objectPropertyRange (.named p) (.cls r) _ => some (p, r)
  | _ => none

/-- The property of an axiom that contributes to a DomainRangeAxiom. -/
def drPropOf (V : Vocab) (ax : Axiom) : Option String :=
  match domainOf ax, rangeOf ax, avfOf V ax with
  | some (p, _), _, _ => some p
  | _, some (p, _), _ => some p
  | _, _, some (p, _) => some p
  | _, _, _ => none

/-- Remove duplicates, keeping first occurrences (structural, for kernel evaluation). -/
def dedupAux (seen : List String) : List String → List String
  | [] => []
  | x :: xs => if seen.contains x then dedupAux seen xs else x :: dedupAux (x :: seen) xs

/-- Remove duplicates, keeping first occurrences. -/
def dedup (xs : List String) : List String := dedupAux [] xs

/-- Domain class contributed by an axiom to property `p`. -/
def domFor (p : String) (ax : Axiom) : Option String :=
  match domainOf ax with
  | some (q, d) => if q = p then some d else none
  | none => none

/-- Range class contributed by an axiom to property `p`. -/
def ranFor (p : String) (ax : Axiom) : Option String :=
  match rangeOf ax with
  | some (q, r) => if q = p then some r else none
  | none => none

/-- All-values-from edge contributed by an axiom to property `p`. -/
def avfFor (V : Vocab) (p : String) (ax : Axiom) : Option Edge :=
  match avfOf V ax with
  | some (q, e) => if q = p then some e else none
  | none => none

/-- Mapping document, "Domain and Range Axioms": one DomainRangeAxiom per property, in order of
first occurrence, with `predicateId: P`, `domainClassIds: [D, ...]`, `rangeClassIds: [R, ...]`
and the all-values-from edges of `P`.  (Grouping by property is the reading of the example,
which shows `Domain: D` and `Range: R` of one property in one object.  Annotations on domain
and range axioms are not carried: simplified.) -/
def domainRangeAxiomsOf (V : Vocab) (axs : List Axiom) : List DomainRangeAxiom :=
  (dedup (axs.filterMap (drPropOf V))).map (fun p =>
    ⟨some p, axs.filterMap (domFor p), axs.filterMap (ranFor p), axs.filterMap (avfFor V p),
     none⟩)

/-- Mapping document, "Property Chain Axioms": `ObjectProperty: P SubPropertyChain: P1 o P2`
⟹ `predicateId: P, chainPredicateIds: [P1, P2]` (all properties named). -/
def chainOf (V : Vocab) : Axiom → Option PropertyChainAxiom
  | .subPropertyChainOf ps (.named p) anns =>
      if ps.all (fun q => q.name?.isSome) then
        some ⟨some p, ps.filterMap OPE.name?, optMeta (metaOfAnns V false none anns)⟩
      else none
  | _ => none

/-- An operand of a genus-differentia intersection: a genus `Gi` (named class) or a
differentia `Pi some Di` (named property and filler). -/
def genusOf : CE → Option String
  | .cls g => some g | _ => none

/-- Differentia `Pi some Di` of an intersection operand. -/
def restrOf : CE → Option ExistentialRestrictionExpression
  | .some (.named p) (.cls d) => some ⟨some p, some d⟩
  | _ => none

/-- An intersection operand is of one of the two allowed forms. -/
def isLdOperand (c : CE) : Bool := (genusOf c).isSome || (restrOf c).isSome

/-- Mapping document, "LogicalDefinitionAxioms": `Class: C EquivalentTo: G1 and ... and Gn and
(P1 some D1) and ... and (Pm some Dm)`, "Where all variables refer to named entities", ⟹
`definedClassId: C, genusIds: [G1, ..., Gn], restrictions: [{propertyId: Pi, fillerId:
Di}, ...]`.  The two operands of the equivalence may come in either order, and the
intersection operands in any order (genus and differentia lists keep their relative order;
reading: the document writes genera first, but OWL intersections are unordered). -/
def ldaOf (V : Vocab) : Axiom → Option LogicalDefinitionAxiom
  | .equivalentClasses [.cls c, .inter xs] anns =>
      if xs.all isLdOperand then
        some ⟨some c, xs.filterMap genusOf, xs.filterMap restrOf,
              optMeta (metaOfAnns V false none anns)⟩
      else none
  | .equivalentClasses [.inter xs, .cls c] anns =>
      if xs.all isLdOperand then
        some ⟨some c, xs.filterMap genusOf, xs.filterMap restrOf,
              optMeta (metaOfAnns V false none anns)⟩
      else none
  | _ => none

/-- README, "Expressive OBO Graphs": "equivalenceSet ... suited to cases where we have
multiple ontologies with the same concept represented using a different URI in each (...
with a direct equivalence axiom between them)".  An equivalence of at least two named classes
⟹ an EquivalentNodesSet with those nodes; the representative is a configuration choice.  (The
mapping document gives no rule for this object: simplified; Observation 7.) -/
def ensOf (V : Vocab) (cfg : Config) : Axiom → Option EquivalentNodesSet
  | .equivalentClasses xs anns =>
      if xs.all (fun c => c.name?.isSome) && 2 ≤ xs.length then
        let ids := xs.filterMap CE.name?
        some ⟨cfg.representative ids, ids, optMeta (metaOfAnns V false none anns)⟩
      else none
  | _ => none

/-! ## Nodes (mapping document, "Nodes") -/

/-- Node type and property type of a declared entity kind ("Analogous rules apply to
individuals and properties"). -/
def kindTypes : EntityKind → NodeType × Option PropertyType
  | .Class => (.CLASS, none)
  | .NamedIndividual => (.INDIVIDUAL, none)
  | .ObjectProperty => (.PROPERTY, some .OBJECT)
  | .DataProperty => (.PROPERTY, some .DATA)
  | .AnnotationProperty => (.PROPERTY, some .ANNOTATION)

/-- Entities that get a node: declared entities and subjects of annotation assertions, in
order of first occurrence. -/
def nodeIdsOf (axs : List Axiom) : List String :=
  dedup (axs.filterMap (fun ax => match ax with
    | .declaration _ e => some e
    | .annotationAssertion s _ => some s
    | _ => none))

/-- Mapping document, "Nodes": `Class: C Annotations: rdfs:label N` ⟹ `id: C, lbl: N, type:
"CLASS"`; README: "Nodes collect all OWL annotations about an entity".  The node of `e`: its
type from its first declaration, its first label as `lbl`, and its other annotations (with the
annotations on them) as its Meta object. -/
def nodeOf (V : Vocab) (axs : List Axiom) (e : String) : Node :=
  let kind := axs.findSome? (fun ax => match ax with
    | .declaration k e' => if e' = e then some k else none
    | _ => none)
  let anns := axs.filterMap (fun ax => match ax with
    | .annotationAssertion s a => if s = e then some a else none
    | _ => none)
  ⟨some e,
   (anns.find? (fun a => V.kind a.prop = .label)).map Annotation.value,
   kind.map (fun k => (kindTypes k).1),
   kind.bind (fun k => (kindTypes k).2),
   optMeta (metaOfAnns V true none anns)⟩

/-! ## The whole mapping -/

/-- An axiom is translated by some rule (declarations and annotation assertions feed nodes). -/
def translated (V : Vocab) (cfg : Config) (ax : Axiom) : Bool :=
  (match ax with | .declaration .. => true | .annotationAssertion .. => true | _ => false) ||
  (edgeOf V cfg ax).isSome || (avfOf V ax).isSome || (domainOf ax).isSome ||
  (rangeOf ax).isSome || (chainOf V ax).isSome || (ldaOf V ax).isSome ||
  (ensOf V cfg ax).isSome

/-- README-owlmapping.md as a function: an ontology to a graph (id: the ontology IRI; Meta:
the ontology annotations, with `version` the version IRI, mapping document "Meta objects"),
plus the axioms no rule translates (README: "Currently the spec does not provide a complete
translation of all OWL axioms"). -/
def fromOwl (V : Vocab) (cfg : Config) (o : Ontology) : Graph × List Axiom :=
  ({ id := o.iri
     lbl := none
     metaObj := optMeta (metaOfAnns V false o.versionIRI o.annotations)
     nodes := (nodeIdsOf o.axioms).map (nodeOf V o.axioms)
     edges := o.axioms.filterMap (edgeOf V cfg)
     equivalentNodesSets := o.axioms.filterMap (ensOf V cfg)
     logicalDefinitionAxioms := o.axioms.filterMap (ldaOf V)
     domainRangeAxioms := domainRangeAxiomsOf V o.axioms
     propertyChainAxioms := o.axioms.filterMap (chainOf V)
     context := none },
   o.axioms.filter (fun ax => !translated V cfg ax))

/-- A graph document holding the graph of one ontology. -/
def documentOfOwl (V : Vocab) (cfg : Config) (o : Ontology) : GraphDocument :=
  ⟨none, none, [(fromOwl V cfg o).1]⟩

/-! ## The OWL reading of a graph (README "Formally, the set of edges correspond to OWL
SubClassOf axioms of two forms"; the mapping rules read backwards) -/

/-- Type of a node id in a graph (first node with that id). -/
def Graph.typeOf (g : Graph) (id : String) : Option NodeType :=
  g.nodes.findSome? (fun n => if n.id = some id then n.type else none)

/-- The OWL axiom an edge stands for.  `is_a`, `subPropertyOf`, `inverseOf` and `type` are
read by their names; any other predicate `P` is read by the node types (`ty`) of subject and
object: individual subject and class object: `I Types: P some D`; individual subject
otherwise: `I Facts: P J`; non-individual subject and individual object: `C SubClassOf: P
value J`; otherwise `C SubClassOf: P some D` (README's second form).  The node types are
needed because the mapping sends four different OWL axioms to the same edge shape
(Observation 6). -/
def edgeAxiom (ty : String → Option NodeType) (e : Edge) : Option Axiom :=
  match e.sub, e.pred, e.obj with
  | some s, some p, some o =>
      if p = "is_a" then some (.subClassOf (.cls s) (.cls o) [])
      else if p = "subPropertyOf" then some (.subObjectPropertyOf (.named s) (.named o) [])
      else if p = "inverseOf" then some (.inverseObjectProperties (.named s) (.named o) [])
      else if p = "type" then some (.classAssertion (.cls o) s [])
      else if ty s = some .INDIVIDUAL then
        if ty o = some .CLASS then some (.classAssertion (.some (.named p) (.cls o)) s [])
        else some (.objectPropertyAssertion (.named p) s o [])
      else if ty o = some .INDIVIDUAL then some (.subClassOf (.cls s) (.hasValue (.named p) o) [])
      else some (.subClassOf (.cls s) (.some (.named p) (.cls o)) [])
  | _, _, _ => none

/-- The OWL axiom of a logical definition: `C EquivalentTo: G1 and ... and (Pm some Dm)`. -/
def ldaAxiom (a : LogicalDefinitionAxiom) : Option Axiom :=
  match a.definedClassId with
  | some c =>
      if a.restrictions.all (fun r => r.propertyId.isSome && r.fillerId.isSome) then
        some (.equivalentClasses [.cls c, .inter (a.genusIds.map CE.cls ++
          a.restrictions.filterMap (fun r => match r.propertyId, r.fillerId with
            | some p, some d => some (CE.some (.named p) (.cls d)) | _, _ => none))] [])
      else none
  | none => none

/-- The OWL axiom of an equivalent nodes set: the named classes are equivalent. -/
def ensAxiom (s : EquivalentNodesSet) : Axiom := .equivalentClasses (s.nodeIds.map CE.cls) []

/-- The OWL axioms of a DomainRangeAxiom: one domain axiom per domain class, one range axiom
per range class, and `C SubClassOf: P only D` per all-values-from edge. -/
def drAxioms (a : DomainRangeAxiom) : List Axiom :=
  match a.predicateId with
  | some p =>
      a.domainClassIds.map (fun d => .objectPropertyDomain (.named p) (.cls d) []) ++
      a.rangeClassIds.map (fun r => .objectPropertyRange (.named p) (.cls r) []) ++
      a.allValuesFromEdges.filterMap (fun e => match e.sub, e.pred, e.obj with
        | some s, some q, some o => some (.subClassOf (.cls s) (.all (.named q) (.cls o)) [])
        | _, _, _ => none)
  | none => []

/-- The OWL axiom of a property chain axiom. -/
def chainAxiom (a : PropertyChainAxiom) : Option Axiom :=
  a.predicateId.map (fun p => .subPropertyChainOf (a.chainPredicateIds.map OPE.named) (.named p) [])

/-- All OWL axioms a graph stands for, given node types `ty`. -/
def Graph.axiomsWith (ty : String → Option NodeType) (g : Graph) : List Axiom :=
  g.edges.filterMap (edgeAxiom ty) ++ g.logicalDefinitionAxioms.filterMap ldaAxiom ++
  g.equivalentNodesSets.map ensAxiom ++ (g.domainRangeAxioms.map drAxioms).flatten ++
  g.propertyChainAxioms.filterMap chainAxiom

/-- All OWL axioms a graph stands for, with its own node types. -/
def Graph.axioms (g : Graph) : List Axiom := g.axiomsWith g.typeOf

/-- A graph holds in an interpretation (node types `ty`). -/
def Graph.Holds (I : Interp) (ty : String → Option NodeType) (g : Graph) : Prop :=
  ∀ ax ∈ g.axiomsWith ty, ax.sat I

/-! ## When node types fit an ontology -/

/-- Node types fit an axiom when they let the edge reading recover it: the subject of a fact
or a class assertion is an individual, the filler of a value restriction is an individual, a
class-level edge has a non-individual subject, the object of a fact is not a class, and the
property of a property edge is not one of the built-in predicate words. -/
def axFits (ty : String → Option NodeType) : Axiom → Bool
  | .subClassOf (.cls c) (.some (.named p) (.cls d)) _ =>
      !builtinPreds.contains p && ty c != some .INDIVIDUAL && ty d != some .INDIVIDUAL
  | .subClassOf (.cls c) (.hasValue (.named p) j) _ =>
      !builtinPreds.contains p && ty c != some .INDIVIDUAL && ty j == some .INDIVIDUAL
  | .objectPropertyAssertion (.named p) i j _ =>
      !builtinPreds.contains p && ty i == some .INDIVIDUAL && ty j != some .CLASS
  | .classAssertion (.some (.named p) (.cls d)) i _ =>
      !builtinPreds.contains p && ty i == some .INDIVIDUAL && ty d == some .CLASS
  | _ => true

/-- Node types fit every axiom of an ontology. -/
def tyFits (ty : String → Option NodeType) (o : Ontology) : Bool := o.axioms.all (axFits ty)

end Owl2Verify.SemWeb.Full.OboGraphs
