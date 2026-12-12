import Owl2Verify.SemWeb.Full.Grddl.Discovery
/-!
  Owl2Verify.SemWeb.Full.Grddl.Rules

  The declarative definition of GRDDL: "GRDDL transformation of N" (`IsTx`) and "GRDDL result
  of IR" (`IsResult`), as one mutual inductive definition with one constructor per normative
  rule of Sections 2 to 5, plus the transformation-property rule of Section 6 and the GRDDL
  vocabulary of Section 9.

  Everything the document delegates to other specifications is a field of `Web`:
  dereferencing IRIs over HTTP with content negotiation and the choice of XML processing
  (XInclude etc., Section 6) give the representations `reps`; the RDF/XML parser `rdfParse`
  ([RDFX]); an XSLT processor `xslt` ([XSLT1]); "other, unspecified, mechanisms" `other`
  (Section 6); IRI resolution `res` ([RFC3986] 5.2).
-/

namespace Owl2Verify.SemWeb.Full.Grddl

/-- The parameters of GRDDL: the Web as seen by an agent, and the processors the document
delegates to. -/
structure Web where
  /-- [RFC3986] 5.2 relative resolution. -/
  res : Resolver
  /-- Representations of the information resource identified by an IRI ([WEBARCH] 2.2, 3.1;
  HTTP and content negotiation), each as an XPath root node. Several entries model several
  representations (content negotiation) and several XPath data models of one representation
  (Section 6: "the corresponding XPath data model may not be fully determined", e.g. with or
  without XInclude). The empty list: nothing retrievable. -/
  reps : IRI → List Rep
  /-- [RDFX]: the RDF graph represented by a conforming RDF/XML document, parsed with the given
  base IRI; `none` if the document is not conforming RDF/XML. -/
  rdfParse : Doc → IRI → Option Graph
  /-- [XSLT1]: the root node of the result tree when the transformation with root node
  `TXNODE` (first argument) is applied to the source root node `R` (second argument); `none`
  if the first is not an XSLT transformation, or the transformation fails or terminates
  (Section 6, `xsl:message` with `terminate="yes"`). -/
  xslt : Doc → Doc → Option Doc
  /-- Section 6: "Transformations may use other, unspecified, mechanisms": the graph the
  transformation identified by the IRI computes from a root node by such a mechanism. -/
  other : IRI → Doc → Option Graph

/-- The IRI `grddl:namespaceTransformation` (Section 3, Section 9). -/
def nsTransformationP : IRI := dataViewNs ++ "namespaceTransformation"

/-- The IRI `grddl:profileTransformation` (Section 5, Section 9). -/
def profileTransformationP : IRI := dataViewNs ++ "profileTransformation"

/-! ## Section 6: transformation properties -/

/-- A transformation property (Section 6, Section 9 `TransformationProperty`): "a function from
XPath document nodes to RDF graphs" that "need not be total". The ones in this model: the
function given by the `i`-th XML representation of the transformation read as XSLT
(`#rule_txprop`), and the unspecified other mechanism. -/
inductive TPId where
  | xsltRep (tx : IRI) (i : Nat)
  | other (tx : IRI)
  deriving DecidableEq, Repr

/-- Applying a transformation property to a root node. For `xsltRep`: Section 6,
`#rule_txprop`: "If RDFXML is the root XPath node of a conforming RDF/XML document that
represents an RDF Graph G, and R is the root node of some XML document and TXNODE is the root
node of an XSLT transformation, and RDFXML is the root node of the XSLT result tree when TXNODE
is applied to R, and TXDOC is an information resource with transformation property TP
represented by an XML document with root node TXNODE then TP relates R to G."  The result is
parsed with "the base IRI of the source document" (Section 2). -/
def tpApply (W : Web) : TPId → Doc → Option Graph
  | .xsltRep tx i, R =>
    match (W.reps tx)[i]? with
    | some p =>
      match W.xslt p.doc R with
      | some out => W.rdfParse out (R.rootBase W.res)
      | none => none
    | none => none
  | .other tx, R => W.other tx R

/-- `tx` has transformation property `tp` ("TXDOC is an information resource with
transformation property TP represented by an XML document with root node TXNODE"). -/
def HasTP (W : Web) (tx : IRI) : TPId → Prop
  | .xsltRep t i => t = tx ∧ i < (W.reps tx).length
  | .other t => t = tx

instance (W : Web) (tx : IRI) (tp : TPId) : Decidable (HasTP W tx tp) := by
  cases tp <;> unfold HasTP <;> infer_instance

/-- The transformation properties of `tx`, enumerated: one per representation, then `other`. -/
def tpsOf (W : Web) (tx : IRI) : List TPId :=
  (List.range (W.reps tx).length).map (TPId.xsltRep tx) ++ [TPId.other tx]

theorem mem_tpsOf {W : Web} {tx : IRI} {tp : TPId} (h : tp ∈ tpsOf W tx) : HasTP W tx tp := by
  simp only [tpsOf, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at h
  rcases h with ⟨i, hi, rfl⟩ | rfl
  · exact ⟨rfl, hi⟩
  · rfl

/-- Section 6, `#rule_txprop`, as a statement about `tpApply`. -/
theorem rule_txprop (W : Web) (tx : IRI) (i : Nat) (p : Rep) (R out : Doc) (G : Graph)
    (hp : (W.reps tx)[i]? = some p) (hx : W.xslt p.doc R = some out)
    (hparse : W.rdfParse out (R.rootBase W.res) = some G) :
    tpApply W (.xsltRep tx i) R = some G := by
  simp [tpApply, hp, hx, hparse]

/-- Section 9: `TransformationProperty` is "a FunctionalProperty that relates XML document root
nodes to RDF graphs": each transformation property gives at most one graph per root node. -/
theorem tp_functional (W : Web) (tp : TPId) (R : Doc) (G G' : Graph)
    (h : tpApply W tp R = some G) (h' : tpApply W tp R = some G') : G = G' := by
  rw [h] at h'; exact Option.some.inj h'

/-- Section 9: "Each Transformation has at least one transformationProperty that is a
TransformationProperty." Holds in the model for every IRI (the `other` property, possibly
defined nowhere). -/
theorem tx_has_tp (W : Web) (tx : IRI) : ∃ tp, HasTP W tx tp := ⟨.other tx, rfl⟩

/-! ## Sections 2 to 5: GRDDL transformations and GRDDL results -/

mutual
/-- `IsTx W N tx`: the resource identified by `tx` is a GRDDL transformation of the XPath root
node `N`. -/
inductive IsTx (W : Web) : Doc → IRI → Prop
  /-- Section 2, `#rule_GRDDL_transformation` (see `attrTransformations`). -/
  | attr {N tx} : tx ∈ attrTransformations W.res N → IsTx W N tx
  /-- Section 4, `#rule_tlrel` (see `tlrelTransformations`). -/
  | tlrel {N tx} : tx ∈ tlrelTransformations W.res N → IsTx W N tx
  /-- Section 3, `#rule_nstx`: "If an information resource NSDOC, identified by an IRI NS has a
  GRDDL result that includes a triple whose subject is NSDOC, whose predicate is the property
  <http://www.w3.org/2003/g/data-view#namespaceTransformation>, and whose object is TX, and an
  information resource IR has an XML representation with root node NODE and with a root
  element with a namespace name NS, then TX is a GRDDL transformation of NODE." -/
  | nstx {NODE ns G tx} : IsResult W ns G →
      Triple.mk (.iri ns) (.iri nsTransformationP) (.iri tx) ∈ G →
      NODE.name.ns = ns → IsTx W NODE tx
  /-- Section 5, `#rule_profiletrans`: "If an information resource PDOC, identified by an IRI
  PNAME has a GRDDL result that includes a triple whose subject is PDOC, whose predicate is
  the property <http://www.w3.org/2003/g/data-view#profileTransformation>, and whose object is
  TX, and an information resource IR has an XML representation with XPath root node NODE that
  has a metadata profile name PNAME, then TX is a GRDDL transformation of NODE." -/
  | profiletrans {NODE pname G tx} : IsResult W pname G →
      Triple.mk (.iri pname) (.iri profileTransformationP) (.iri tx) ∈ G →
      pname ∈ profileNames W.res NODE → IsTx W NODE tx

/-- `IsResult W ir G`: `G` is a GRDDL result of the information resource identified by `ir`. -/
inductive IsResult (W : Web) : IRI → Graph → Prop
  /-- Section 2, `#rule_result`: "If an information resource IR is represented by an XML
  document with an XPath root node R, and R has a GRDDL transformation with a transformation
  property TP, and TP applied to R gives an RDF Graph G, then G is a GRDDL result of IR." -/
  | result {ir p tx tp G} : p ∈ W.reps ir → IsTx W p.doc tx → HasTP W tx tp →
      tpApply W tp p.doc = some G → IsResult W ir G
  /-- Section 2, `#rule_merge`: "If F and G are GRDDL results of IR, then the merge of F and G
  is also a GRDDL result of IR." -/
  | merge {ir F G} : IsResult W ir F → IsResult W ir G → IsResult W ir (merge F G)
  /-- Section 3, `#rule_rdfxbase`: "If an information resource IR is represented by a
  conforming RDF/XML document, then the RDF graph represented by that document is a GRDDL
  result of IR."  (RDF/XML recognised by media type or `rdf:RDF` root; parsed with the
  document's own base IRI.) -/
  | rdfxbase {ir p G} : p ∈ W.reps ir → p.IsRdfXml = true →
      W.rdfParse p.doc p.doc.entityBase = some G → IsResult W ir G
end

/-- Section 7: "A GRDDL-aware agent is a software module that computes GRDDL results of
information resources": a function from IRIs to lists of graphs. -/
def GrddlAwareAgent := IRI → List Graph

/-- Soundness of an agent: everything it computes is a GRDDL result. -/
def GrddlAwareAgent.Sound (W : Web) (a : GrddlAwareAgent) : Prop :=
  ∀ ir G, G ∈ a ir → IsResult W ir G

/-! ## Monotonicity in the representations -/

/-- `W'` offers every representation `W` offers (at the same positions) and possibly more,
its XSLT processor and other mechanisms succeed wherever those of `W` do (with the same
output), and resolution and parsing are the same. Models an agent that retrieves more
representations (content negotiation, test cases `langconneg3`, `multipleRepresentations3`)
and, read backwards, an agent whose security policy refuses some transformations (Section 8). -/
def Web.Extends (W W' : Web) : Prop :=
  W'.res = W.res ∧ W'.rdfParse = W.rdfParse ∧
  (∀ a b d, W.xslt a b = some d → W'.xslt a b = some d) ∧
  (∀ tx R G, W.other tx R = some G → W'.other tx R = some G) ∧
  ∀ ir, ∃ extra, W'.reps ir = W.reps ir ++ extra

theorem tpApply_extends {W W' : Web} (h : W.Extends W') (tp : TPId) (R : Doc) (G : Graph)
    (hg : tpApply W tp R = some G) : tpApply W' tp R = some G := by
  obtain ⟨hres, hparse, hx, ho, hreps⟩ := h
  cases tp with
  | xsltRep tx i =>
    obtain ⟨extra, he⟩ := hreps tx
    simp only [tpApply] at hg ⊢
    rw [he, hres, hparse]
    cases hp : (W.reps tx)[i]? with
    | none => simp [hp] at hg
    | some p =>
      rw [hp] at hg
      have : (W.reps tx ++ extra)[i]? = some p := by
        rw [List.getElem?_append_left (by
          rcases Nat.lt_or_ge i (W.reps tx).length with hi | hi
          · exact hi
          · rw [List.getElem?_eq_none hi] at hp; cases hp)]
        exact hp
      rw [this]
      simp only at hg ⊢
      cases hxo : W.xslt p.doc R with
      | none => simp [hxo] at hg
      | some out =>
        rw [hxo] at hg
        rw [hx _ _ _ hxo]
        exact hg
  | other tx => exact ho _ _ _ hg

theorem hasTP_extends {W W' : Web} (h : W.Extends W') (tx : IRI) (tp : TPId)
    (ht : HasTP W tx tp) : HasTP W' tx tp := by
  obtain ⟨-, -, -, -, hreps⟩ := h
  cases tp with
  | xsltRep t i =>
    obtain ⟨rfl, hi⟩ := ht
    obtain ⟨extra, he⟩ := hreps t
    refine ⟨rfl, ?_⟩
    rw [he, List.length_append]; omega
  | other t => exact ht

mutual
/-- Monotonicity (transformations): retrieving more representations never loses a GRDDL
transformation. -/
theorem IsTx.mono {W W' : Web} (h : W.Extends W') {N : Doc} {tx : IRI} :
    IsTx W N tx → IsTx W' N tx
  | .attr m => .attr (by rw [h.1]; exact m)
  | .tlrel m => .tlrel (by rw [h.1]; exact m)
  | .nstx r m e => .nstx (IsResult.mono h r) m e
  | .profiletrans r m e => .profiletrans (IsResult.mono h r) m (by rw [h.1]; exact e)

/-- Monotonicity (results): retrieving more representations never loses a GRDDL result. -/
theorem IsResult.mono {W W' : Web} (h : W.Extends W') {ir : IRI} {G : Graph} :
    IsResult W ir G → IsResult W' ir G
  | .result hp ht htp ha => by
    obtain ⟨extra, he⟩ := h.2.2.2.2 ir
    exact .result (by rw [he]; exact List.mem_append_left _ hp) (IsTx.mono h ht)
      (hasTP_extends h _ _ htp) (tpApply_extends h _ _ _ ha)
  | .merge r1 r2 => .merge (IsResult.mono h r1) (IsResult.mono h r2)
  | .rdfxbase hp hx hparse => by
    obtain ⟨extra, he⟩ := h.2.2.2.2 ir
    exact .rdfxbase (by rw [he]; exact List.mem_append_left _ hp) hx (by rw [h.2.1]; exact hparse)
end

/-- `#rule_merge` applied to a non-empty family: the merge of GRDDL results is a GRDDL result. -/
theorem isResult_mergeAll (W : Web) (ir : IRI) :
    ∀ (gs : List Graph), gs ≠ [] → (∀ g ∈ gs, IsResult W ir g) → IsResult W ir (mergeAll gs)
  | [], h, _ => absurd rfl h
  | g :: gs, _, hall => by
    simp only [mergeAll]
    have key : ∀ (gs : List Graph) (g : Graph), IsResult W ir g →
        (∀ x ∈ gs, IsResult W ir x) → IsResult W ir (gs.foldl merge g) := by
      intro gs
      induction gs with
      | nil => intro g hg _; exact hg
      | cons x xs ih =>
        intro g hg hgs
        exact ih _ (.merge hg (hgs x (by simp))) (fun y hy => hgs y (by simp [hy]))
    exact key gs g (hall g (by simp)) (fun x hx => hall x (by simp [hx]))

/-! ## Section 9: the GRDDL vocabulary -/

/-- The terms of the GRDDL vocabulary (Section 9). -/
inductive VTerm where
  | transformation | namespaceTransformation | profileTransformation | result
  | transformationProperty | Transformation | TransformationProperty
  | RootNode | RDFGraph | InformationResource
  deriving DecidableEq, Repr

/-- All ten terms, in the document's order. -/
def VTerm.all : List VTerm :=
  [.transformation, .namespaceTransformation, .profileTransformation, .result,
   .transformationProperty, .Transformation, .TransformationProperty, .RootNode, .RDFGraph,
   .InformationResource]

/-- Section 9: the local name of each term in `http://www.w3.org/2003/g/data-view#`. -/
def VTerm.lname : VTerm → String
  | .transformation => "transformation"
  | .namespaceTransformation => "namespaceTransformation"
  | .profileTransformation => "profileTransformation"
  | .result => "result"
  | .transformationProperty => "transformationProperty"
  | .Transformation => "Transformation"
  | .TransformationProperty => "TransformationProperty"
  | .RootNode => "RootNode"
  | .RDFGraph => "RDFGraph"
  | .InformationResource => "InformationResource"

/-- The IRI of a term. -/
def VTerm.iri (t : VTerm) : IRI := dataViewNs ++ t.lname

/-- The kind of each term: the markup class of its entry (`-rdf-Property`,
`-owl-FunctionalProperty`, `-rdfs-Class`). -/
inductive VKind where
  | property | functionalProperty | class_
  deriving DecidableEq, Repr

/-- Section 9 markup: `transformation`, `namespaceTransformation`, `profileTransformation`,
`result` are `rdf:Property`; `transformationProperty` is marked `owl:FunctionalProperty`; the
other five are `rdfs:Class`. -/
def VTerm.kind : VTerm → VKind
  | .transformation | .namespaceTransformation | .profileTransformation | .result => .property
  | .transformationProperty => .functionalProperty
  | _ => .class_

/-- Section 9 domains: transformation "domain: RootNode"; result "domain:
InformationResource"; transformationProperty "domain: Transformation". -/
def VTerm.domain : VTerm → Option VTerm
  | .transformation => some .RootNode
  | .result => some .InformationResource
  | .transformationProperty => some .Transformation
  | _ => none

/-- Section 9 ranges: transformation, namespaceTransformation, profileTransformation "range:
Transformation"; result "range: RDFGraph"; transformationProperty "range:
TransformationProperty". -/
def VTerm.range : VTerm → Option VTerm
  | .transformation | .namespaceTransformation | .profileTransformation => some .Transformation
  | .result => some .RDFGraph
  | .transformationProperty => some .TransformationProperty
  | _ => none

/-- Section 9 subclass statements: Transformation "an InformationResource that ...";
TransformationProperty "a FunctionalProperty" (an OWL class, given by its IRI). -/
def VTerm.superClass : VTerm → Option IRI
  | .Transformation => some (dataViewNs ++ "InformationResource")
  | .TransformationProperty => some "http://www.w3.org/2002/07/owl#FunctionalProperty"
  | _ => none

/-- Section 9: "The following term is introduced here as an XHTML link relationship name and
RDF property name: transformation" (only that one is a link relation of the profile). -/
def VTerm.isLinkRelation (t : VTerm) : Bool := t == .transformation

/-- RDF/OWL triples for the vocabulary, as the namespace document's markup states them. -/
def vocabGraph : Graph :=
  let rdfType := Term.iri (rdfNs ++ "type")
  let kindIri : VKind → IRI
    | .property => rdfNs ++ "Property"
    | .functionalProperty => "http://www.w3.org/2002/07/owl#FunctionalProperty"
    | .class_ => "http://www.w3.org/2000/01/rdf-schema#Class"
  VTerm.all.flatMap fun t =>
    [⟨.iri t.iri, rdfType, .iri (kindIri t.kind)⟩] ++
    (match t.domain with
     | some d => [⟨.iri t.iri, .iri "http://www.w3.org/2000/01/rdf-schema#domain", .iri d.iri⟩]
     | none => []) ++
    (match t.range with
     | some r => [⟨.iri t.iri, .iri "http://www.w3.org/2000/01/rdf-schema#range", .iri r.iri⟩]
     | none => []) ++
    (match t.superClass with
     | some c => [⟨.iri t.iri, .iri "http://www.w3.org/2000/01/rdf-schema#subClassOf", .iri c⟩]
     | none => [])

/-- Section 9: "these RDF data do not include any triples whose predicate is
grddl:profileTransformation". -/
theorem vocab_no_profileTransformation :
    vocabGraph.all (fun t => t.p != .iri profileTransformationP) = true := by
  decide +kernel

/-- Section 9 ranges agree with the rules: the object of a `namespaceTransformation` or
`profileTransformation` triple used by `#rule_nstx` / `#rule_profiletrans` is a
Transformation, and `transformation` relates root nodes (domain RootNode) to Transformations. -/
theorem vocab_ranges :
    VTerm.namespaceTransformation.range = some .Transformation ∧
    VTerm.profileTransformation.range = some .Transformation ∧
    VTerm.transformation.domain = some .RootNode ∧
    VTerm.transformation.range = some .Transformation := by decide

/-- The vocabulary IRIs used by the rules are the vocabulary's. -/
theorem vocab_iris :
    VTerm.namespaceTransformation.iri = nsTransformationP ∧
    VTerm.profileTransformation.iri = profileTransformationP ∧
    VTerm.transformation.iri = grddlTransformationAttr.ns ++ grddlTransformationAttr.lname := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Grddl
