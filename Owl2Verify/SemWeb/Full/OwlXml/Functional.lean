import Owl2Verify.SemWeb.Full.OwlXml.Struct

/-!
# The functional-style syntax as the notational variant (Section 1)

Part 7 of `Owl2Verify.SemWeb.Full.OwlXml`.  Section 1: "the XML serialization can be seen as a
notational variant of the functional syntax".  This file makes the claim executable: a total
printer `functional` from structural objects to functional-style syntax text (Syntax Appendix
13 grammar, full IRIs only, single spaces), whose keywords are exactly the element names of the
schema (`AxiomBody.keyword` etc.).  It is a printer only (no parser: the functional-style
grammar is the subject of another specification); it serves to state, on the examples, that the
XML element tree and the functional text have the same shape.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-- Join strings with single spaces. -/
def joinSp : List String → String
  | [] => ""
  | [a] => a
  | a :: rest => a ++ " " ++ joinSp rest

/-- `<iri>` -/
def fIri (i : IRI) : String := "<" ++ i ++ ">"

/-- `quotedString`: `"` and `\` are escaped (Syntax 2.3). -/
def fQuote (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap fun c =>
    if c == '"' then ['\\', '"'] else if c == '\\' then ['\\', '\\'] else [c]) ++ "\""

/-- Literals (Syntax 5.7). -/
def fLit : Literal → String
  | .typed l d => fQuote l ++ "^^" ++ fIri d
  | .plain l => fQuote l
  | .lang l t => fQuote l ++ "@" ++ t

/-- Individuals (Syntax 5.6). -/
def fInd : Individual → String
  | .named i => fIri i
  | .anon n => "_:" ++ n

/-- Object property expressions. -/
def fOpe : OPE → String
  | .prop i => fIri i
  | .inv i => "ObjectInverseOf(" ++ fIri i ++ ")"

mutual
def fDR : DataRange → String
  | .datatype i => fIri i
  | .intersection ds => "DataIntersectionOf(" ++ joinSp (fDRs ds) ++ ")"
  | .union ds => "DataUnionOf(" ++ joinSp (fDRs ds) ++ ")"
  | .complement d => "DataComplementOf(" ++ fDR d ++ ")"
  | .oneOf ls => "DataOneOf(" ++ joinSp (ls.map fLit) ++ ")"
  | .restriction dt fs =>
      "DatatypeRestriction(" ++ joinSp (fIri dt :: fs.map (fun f => fIri f.facet ++ " " ++ fLit f.value)) ++ ")"
def fDRs : DRs → List String
  | .nil => []
  | .cons h t => fDR h :: fDRs t
end

mutual
def fCE : ClassExpr → String
  | .cls i => fIri i
  | .intersection cs => "ObjectIntersectionOf(" ++ joinSp (fCEs cs) ++ ")"
  | .union cs => "ObjectUnionOf(" ++ joinSp (fCEs cs) ++ ")"
  | .complement c => "ObjectComplementOf(" ++ fCE c ++ ")"
  | .oneOf is => "ObjectOneOf(" ++ joinSp (is.map fInd) ++ ")"
  | .someValuesFrom p c => "ObjectSomeValuesFrom(" ++ fOpe p ++ " " ++ fCE c ++ ")"
  | .allValuesFrom p c => "ObjectAllValuesFrom(" ++ fOpe p ++ " " ++ fCE c ++ ")"
  | .hasValue p i => "ObjectHasValue(" ++ fOpe p ++ " " ++ fInd i ++ ")"
  | .hasSelf p => "ObjectHasSelf(" ++ fOpe p ++ ")"
  | .minCard n p => "ObjectMinCardinality(" ++ toString n ++ " " ++ fOpe p ++ ")"
  | .minCardQ n p c => "ObjectMinCardinality(" ++ toString n ++ " " ++ fOpe p ++ " " ++ fCE c ++ ")"
  | .maxCard n p => "ObjectMaxCardinality(" ++ toString n ++ " " ++ fOpe p ++ ")"
  | .maxCardQ n p c => "ObjectMaxCardinality(" ++ toString n ++ " " ++ fOpe p ++ " " ++ fCE c ++ ")"
  | .exactCard n p => "ObjectExactCardinality(" ++ toString n ++ " " ++ fOpe p ++ ")"
  | .exactCardQ n p c => "ObjectExactCardinality(" ++ toString n ++ " " ++ fOpe p ++ " " ++ fCE c ++ ")"
  | .dataSomeValuesFrom ps d => "DataSomeValuesFrom(" ++ joinSp (ps.map fIri ++ [fDR d]) ++ ")"
  | .dataAllValuesFrom ps d => "DataAllValuesFrom(" ++ joinSp (ps.map fIri ++ [fDR d]) ++ ")"
  | .dataHasValue p l => "DataHasValue(" ++ fIri p ++ " " ++ fLit l ++ ")"
  | .dataMinCard n p => "DataMinCardinality(" ++ toString n ++ " " ++ fIri p ++ ")"
  | .dataMinCardQ n p d => "DataMinCardinality(" ++ toString n ++ " " ++ fIri p ++ " " ++ fDR d ++ ")"
  | .dataMaxCard n p => "DataMaxCardinality(" ++ toString n ++ " " ++ fIri p ++ ")"
  | .dataMaxCardQ n p d => "DataMaxCardinality(" ++ toString n ++ " " ++ fIri p ++ " " ++ fDR d ++ ")"
  | .dataExactCard n p => "DataExactCardinality(" ++ toString n ++ " " ++ fIri p ++ ")"
  | .dataExactCardQ n p d => "DataExactCardinality(" ++ toString n ++ " " ++ fIri p ++ " " ++ fDR d ++ ")"
def fCEs : CEs → List String
  | .nil => []
  | .cons h t => fCE h :: fCEs t
end

/-- Annotation values and subjects. -/
def fAnnVal : AnnVal → String
  | .iri i => fIri i
  | .anon n => "_:" ++ n
  | .lit l => fLit l

/-- Annotation subjects. -/
def fAnnSubj : AnnSubj → String
  | .iri i => fIri i
  | .anon n => "_:" ++ n

mutual
def fAnn : Annotation → String
  | .mk anns p v => "Annotation(" ++ joinSp (fAnns anns ++ [fIri p, fAnnVal v]) ++ ")"
def fAnns : Anns → List String
  | .nil => []
  | .cons h t => fAnn h :: fAnns t
end

/-- Entities in declarations. -/
def fEntity (e : Entity) : String := e.kind.keyword ++ "(" ++ fIri e.iri ++ ")"

/-- Sub-object-property expressions. -/
def fSubOpe : SubOPE → String
  | .prop p => fOpe p
  | .chain ps => "ObjectPropertyChain(" ++ joinSp (ps.map fOpe) ++ ")"

/-- Arguments of an axiom. -/
def fArgs : AxiomBody → List String
  | .declaration e => [fEntity e]
  | .subClassOf a b => [fCE a, fCE b]
  | .equivalentClasses cs => cs.map fCE
  | .disjointClasses cs => cs.map fCE
  | .disjointUnion c cs => fIri c :: cs.map fCE
  | .subObjectPropertyOf a b => [fSubOpe a, fOpe b]
  | .equivalentObjectProperties ps => ps.map fOpe
  | .disjointObjectProperties ps => ps.map fOpe
  | .inverseObjectProperties a b => [fOpe a, fOpe b]
  | .objectPropertyDomain p c => [fOpe p, fCE c]
  | .objectPropertyRange p c => [fOpe p, fCE c]
  | .functionalObjectProperty p => [fOpe p]
  | .inverseFunctionalObjectProperty p => [fOpe p]
  | .reflexiveObjectProperty p => [fOpe p]
  | .irreflexiveObjectProperty p => [fOpe p]
  | .symmetricObjectProperty p => [fOpe p]
  | .asymmetricObjectProperty p => [fOpe p]
  | .transitiveObjectProperty p => [fOpe p]
  | .subDataPropertyOf a b => [fIri a, fIri b]
  | .equivalentDataProperties ps => ps.map fIri
  | .disjointDataProperties ps => ps.map fIri
  | .dataPropertyDomain p c => [fIri p, fCE c]
  | .dataPropertyRange p d => [fIri p, fDR d]
  | .functionalDataProperty p => [fIri p]
  | .datatypeDefinition dt d => [fIri dt, fDR d]
  | .hasKey c ops dps => [fCE c, "(" ++ joinSp (ops.map fOpe) ++ ")", "(" ++ joinSp (dps.map fIri) ++ ")"]
  | .sameIndividual is => is.map fInd
  | .differentIndividuals is => is.map fInd
  | .classAssertion c i => [fCE c, fInd i]
  | .objectPropertyAssertion p s t => [fOpe p, fInd s, fInd t]
  | .negativeObjectPropertyAssertion p s t => [fOpe p, fInd s, fInd t]
  | .dataPropertyAssertion p s l => [fIri p, fInd s, fLit l]
  | .negativeDataPropertyAssertion p s l => [fIri p, fInd s, fLit l]
  | .annotationAssertion p s v => [fIri p, fAnnSubj s, fAnnVal v]
  | .subAnnotationPropertyOf a b => [fIri a, fIri b]
  | .annotationPropertyDomain p d => [fIri p, fIri d]
  | .annotationPropertyRange p r => [fIri p, fIri r]

/-- An axiom in functional-style syntax: keyword, annotations, arguments. -/
def fAxiom (a : Axiom) : String :=
  a.body.keyword ++ "(" ++ joinSp (a.anns.map fAnn ++ fArgs a.body) ++ ")"

/-- `Ontology(...)` of the functional-style syntax (Syntax 3.7), preceded by the prefix
declarations `Prefix(name:=<iri>)`. -/
def functional (d : OntologyDocument) : String :=
  let o := d.ontology
  joinSp (d.prefixes.map (fun p => "Prefix(" ++ p.name ++ ":=" ++ fIri p.iri ++ ")") ++
    ["Ontology(" ++ joinSp ((match o.ontologyIRI with | some i => [fIri i] | none => []) ++
      (match o.versionIRI with | some i => [fIri i] | none => []) ++
      o.imports.map (fun i => "Import(" ++ fIri i ++ ")") ++ o.anns.map fAnn ++
      o.axioms.map fAxiom) ++ ")"])

end Owl2Verify.SemWeb.Full.OwlXml
