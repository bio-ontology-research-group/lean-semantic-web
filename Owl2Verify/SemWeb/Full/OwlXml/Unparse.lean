import Owl2Verify.SemWeb.Full.OwlXml.Parse

/-!
# From structural objects to XML (Sections 1, 5)

Part 5b of `Owl2Verify.SemWeb.Full.OwlXml`: the total mapping `toXml` from an
`OntologyDocument` to an XML element tree, the inverse direction of `fromXml`.  "The local
parts of the names used in the XML Schema are the same as the names of their corresponding
elements from the structural specification" (Section 1): the element produced for an axiom,
class expression or data range is named by its `keyword` (`toXml_axiom_name` etc.).

The tree contains absolute IRIs only (no `xml:base`, no `abbreviatedIRI`): the normal form of
Section 5's "resolve all the IRIs and expand the abbreviated IRIs".  `Prefix` elements are
written from `OntologyDocument.prefixes`.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-- An element of the OWL namespace with children. -/
def oel (n : String) (attrs : List (QName × String)) (kids : List XNode) : XNode :=
  XNode.mk (owlName n) attrs kids

/-- The `IRI` attribute. -/
def iriAttr (i : IRI) : List (QName × String) := [(attrName "IRI", i)]

/-- An entity element with an `IRI` attribute. -/
def entNode (kw : String) (i : IRI) : XNode := oel kw (iriAttr i) []

/-- `Literal` element. -/
def litNode : Literal → XNode
  | .typed l d => oel "Literal" [(attrName "datatypeIRI", d)] [.text l]
  | .plain l => oel "Literal" [] [.text l]
  | .lang l t => oel "Literal" [(xmlAttr "lang", t)] [.text l]

/-- `Individual` element. -/
def indNode : Individual → XNode
  | .named i => entNode "NamedIndividual" i
  | .anon n => oel "AnonymousIndividual" [(attrName "nodeID", n)] []

/-- `ObjectPropertyExpression` element. -/
def opeNode : OPE → XNode
  | .prop i => entNode "ObjectProperty" i
  | .inv i => oel "ObjectInverseOf" [] [entNode "ObjectProperty" i]

/-- `FacetRestriction` element. -/
def facetNode (f : FacetRestriction) : XNode :=
  oel "FacetRestriction" [(attrName "facet", f.facet)] [litNode f.value]

mutual
/-- `DataRange` element. -/
def drNode : DataRange → XNode
  | .datatype i => entNode "Datatype" i
  | .intersection ds => oel "DataIntersectionOf" [] (drNodes ds)
  | .union ds => oel "DataUnionOf" [] (drNodes ds)
  | .complement d => oel "DataComplementOf" [] [drNode d]
  | .oneOf ls => oel "DataOneOf" [] (ls.map litNode)
  | .restriction dt fs => oel "DatatypeRestriction" [] (entNode "Datatype" dt :: fs.map facetNode)

/-- Children for a list of data ranges. -/
def drNodes : DRs → List XNode
  | .nil => []
  | .cons h t => drNode h :: drNodes t
end

/-- The attribute `cardinality`. -/
def cardAttr (n : Nat) : List (QName × String) := [(attrName "cardinality", toString n)]

mutual
/-- `ClassExpression` element. -/
def ceNode : ClassExpr → XNode
  | .cls i => entNode "Class" i
  | .intersection cs => oel "ObjectIntersectionOf" [] (ceNodes cs)
  | .union cs => oel "ObjectUnionOf" [] (ceNodes cs)
  | .complement c => oel "ObjectComplementOf" [] [ceNode c]
  | .oneOf is => oel "ObjectOneOf" [] (is.map indNode)
  | .someValuesFrom p c => oel "ObjectSomeValuesFrom" [] [opeNode p, ceNode c]
  | .allValuesFrom p c => oel "ObjectAllValuesFrom" [] [opeNode p, ceNode c]
  | .hasValue p i => oel "ObjectHasValue" [] [opeNode p, indNode i]
  | .hasSelf p => oel "ObjectHasSelf" [] [opeNode p]
  | .minCard n p => oel "ObjectMinCardinality" (cardAttr n) [opeNode p]
  | .minCardQ n p c => oel "ObjectMinCardinality" (cardAttr n) [opeNode p, ceNode c]
  | .maxCard n p => oel "ObjectMaxCardinality" (cardAttr n) [opeNode p]
  | .maxCardQ n p c => oel "ObjectMaxCardinality" (cardAttr n) [opeNode p, ceNode c]
  | .exactCard n p => oel "ObjectExactCardinality" (cardAttr n) [opeNode p]
  | .exactCardQ n p c => oel "ObjectExactCardinality" (cardAttr n) [opeNode p, ceNode c]
  | .dataSomeValuesFrom ps d => oel "DataSomeValuesFrom" [] (ps.map (entNode "DataProperty") ++ [drNode d])
  | .dataAllValuesFrom ps d => oel "DataAllValuesFrom" [] (ps.map (entNode "DataProperty") ++ [drNode d])
  | .dataHasValue p l => oel "DataHasValue" [] [entNode "DataProperty" p, litNode l]
  | .dataMinCard n p => oel "DataMinCardinality" (cardAttr n) [entNode "DataProperty" p]
  | .dataMinCardQ n p d => oel "DataMinCardinality" (cardAttr n) [entNode "DataProperty" p, drNode d]
  | .dataMaxCard n p => oel "DataMaxCardinality" (cardAttr n) [entNode "DataProperty" p]
  | .dataMaxCardQ n p d => oel "DataMaxCardinality" (cardAttr n) [entNode "DataProperty" p, drNode d]
  | .dataExactCard n p => oel "DataExactCardinality" (cardAttr n) [entNode "DataProperty" p]
  | .dataExactCardQ n p d => oel "DataExactCardinality" (cardAttr n) [entNode "DataProperty" p, drNode d]

/-- Children for a list of class expressions. -/
def ceNodes : CEs → List XNode
  | .nil => []
  | .cons h t => ceNode h :: ceNodes t
end

/-- An `IRI` element (annotation subjects and values, annotation property domains/ranges). -/
def iriNode (i : IRI) : XNode := oel "IRI" [] [.text i]

/-- `AnnotationValue` element. -/
def annValNode : AnnVal → XNode
  | .iri i => iriNode i
  | .anon n => oel "AnonymousIndividual" [(attrName "nodeID", n)] []
  | .lit l => litNode l

/-- `AnnotationSubject` element. -/
def annSubjNode : AnnSubj → XNode
  | .iri i => iriNode i
  | .anon n => oel "AnonymousIndividual" [(attrName "nodeID", n)] []

mutual
/-- `Annotation` element. -/
def annNode : Annotation → XNode
  | .mk anns p v => oel "Annotation" [] (annNodes anns ++ [entNode "AnnotationProperty" p, annValNode v])

/-- Children for a list of annotations. -/
def annNodes : Anns → List XNode
  | .nil => []
  | .cons h t => annNode h :: annNodes t
end

/-- `SubObjectPropertyExpression` element. -/
def subOpeNode : SubOPE → XNode
  | .prop p => opeNode p
  | .chain ps => oel "ObjectPropertyChain" [] (ps.map opeNode)

/-- Entity element of a `Declaration`. -/
def entityNode (e : Entity) : XNode := entNode e.kind.keyword e.iri

/-- The arguments of an axiom (after its annotations). -/
def axiomArgs : AxiomBody → List XNode
  | .declaration e => [entityNode e]
  | .subClassOf a b => [ceNode a, ceNode b]
  | .equivalentClasses cs => cs.map ceNode
  | .disjointClasses cs => cs.map ceNode
  | .disjointUnion c cs => entNode "Class" c :: cs.map ceNode
  | .subObjectPropertyOf a b => [subOpeNode a, opeNode b]
  | .equivalentObjectProperties ps => ps.map opeNode
  | .disjointObjectProperties ps => ps.map opeNode
  | .inverseObjectProperties a b => [opeNode a, opeNode b]
  | .objectPropertyDomain p c => [opeNode p, ceNode c]
  | .objectPropertyRange p c => [opeNode p, ceNode c]
  | .functionalObjectProperty p => [opeNode p]
  | .inverseFunctionalObjectProperty p => [opeNode p]
  | .reflexiveObjectProperty p => [opeNode p]
  | .irreflexiveObjectProperty p => [opeNode p]
  | .symmetricObjectProperty p => [opeNode p]
  | .asymmetricObjectProperty p => [opeNode p]
  | .transitiveObjectProperty p => [opeNode p]
  | .subDataPropertyOf a b => [entNode "DataProperty" a, entNode "DataProperty" b]
  | .equivalentDataProperties ps => ps.map (entNode "DataProperty")
  | .disjointDataProperties ps => ps.map (entNode "DataProperty")
  | .dataPropertyDomain p c => [entNode "DataProperty" p, ceNode c]
  | .dataPropertyRange p d => [entNode "DataProperty" p, drNode d]
  | .functionalDataProperty p => [entNode "DataProperty" p]
  | .datatypeDefinition dt d => [entNode "Datatype" dt, drNode d]
  | .hasKey c ops dps => ceNode c :: ops.map opeNode ++ dps.map (entNode "DataProperty")
  | .sameIndividual is => is.map indNode
  | .differentIndividuals is => is.map indNode
  | .classAssertion c i => [ceNode c, indNode i]
  | .objectPropertyAssertion p s t => [opeNode p, indNode s, indNode t]
  | .negativeObjectPropertyAssertion p s t => [opeNode p, indNode s, indNode t]
  | .dataPropertyAssertion p s l => [entNode "DataProperty" p, indNode s, litNode l]
  | .negativeDataPropertyAssertion p s l => [entNode "DataProperty" p, indNode s, litNode l]
  | .annotationAssertion p s v => [entNode "AnnotationProperty" p, annSubjNode s, annValNode v]
  | .subAnnotationPropertyOf a b => [entNode "AnnotationProperty" a, entNode "AnnotationProperty" b]
  | .annotationPropertyDomain p d => [entNode "AnnotationProperty" p, iriNode d]
  | .annotationPropertyRange p r => [entNode "AnnotationProperty" p, iriNode r]

/-- Axiom element: annotations, then the arguments. -/
def axiomNode (a : Axiom) : XNode :=
  oel a.body.keyword [] (a.anns.map annNode ++ axiomArgs a.body)

/-- `Prefix` element. -/
def prefixNode (p : PrefixDecl) : XNode :=
  oel "Prefix" [(attrName "name", p.name), (attrName "IRI", p.iri)] []

/-- `Import` element. -/
def importNode (i : IRI) : XNode := oel "Import" [] [.text i]

/-- The mapping from structural objects to the XML serialization (total, executable). -/
def toXml (d : OntologyDocument) : XNode :=
  let o := d.ontology
  let attrs :=
    (match o.ontologyIRI with | some i => [(attrName "ontologyIRI", i)] | none => []) ++
    (match o.versionIRI with | some i => [(attrName "versionIRI", i)] | none => [])
  oel "Ontology" attrs
    (d.prefixes.map prefixNode ++ o.imports.map importNode ++ o.anns.map annNode ++
     o.axioms.map axiomNode)

/-- Section 1: the element of an axiom is named like its functional-style keyword. -/
theorem axiomNode_name (a : Axiom) : (axiomNode a).qname = owlName a.body.keyword := by
  simp [axiomNode, oel, XNode.mk, XNode.qname]

/-- The element of a class expression is named like its keyword. -/
theorem ceNode_name (c : ClassExpr) : (ceNode c).qname = owlName c.keyword := by
  cases c <;> simp [ceNode, oel, entNode, XNode.mk, XNode.qname, ClassExpr.keyword]

/-- The element of a data range is named like its keyword. -/
theorem drNode_name (d : DataRange) : (drNode d).qname = owlName d.keyword := by
  cases d <;> simp [drNode, oel, entNode, XNode.mk, XNode.qname, DataRange.keyword]

end Owl2Verify.SemWeb.Full.OwlXml
