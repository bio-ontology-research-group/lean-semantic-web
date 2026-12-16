import Owl2Verify.SemWeb.Full.Prov.Dm
/-!
  Owl2Verify.SemWeb.Full.Prov.Ontology

  PROV-O: The PROV Ontology, W3C Recommendation 30 April 2013
  (https://www.w3.org/TR/2013/REC-prov-o-20130430/), with the OWL file served at
  https://www.w3.org/ns/prov-o as Turtle (fetched 2026-12-10).  Every class, property and
  logical axiom of the file, every assertion of the structural PROV annotation properties and
  every label, as data; the normative tables of the document (Section 2 category lists,
  Tables 2 and 3 of §3.3, Appendix B Table 5) as data, cross-checked against the file by
  `decide`; a direct-semantics reading of the axiom kinds used (OWL 2 Direct Semantics,
  restricted to these constructs) and a forward-chaining saturation used to check the
  document's Example 7.

  The data block between the markers GENERATED-BEGIN / GENERATED-END was produced by a small
  script from the downloaded Turtle file (scratch directory, `scripts/gen_onto.py`); it is
  transcribed, not hand-typed.  Not transcribed: rdfs:comment (82), prov:definition (32),
  prov:editorsDefinition (8), prov:editorialNote (16), rdfs:isDefinedBy (96), rdfs:seeAlso (10)
  (free text and links with no logical content).
-/

namespace Owl2Verify.SemWeb.Full.Prov.Ontology

/-! GENERATED-BEGIN -/
/-- The PROV namespace names used in prov-o.ttl (95). -/
inductive P where
  | «Activity»
  | «ActivityInfluence»
  | «Agent»
  | «AgentInfluence»
  | «Association»
  | «Attribution»
  | «Bundle»
  | «Collection»
  | «Communication»
  | «Delegation»
  | «Derivation»
  | «EmptyCollection»
  | «End»
  | «Entity»
  | «EntityInfluence»
  | «Generation»
  | «Influence»
  | «InstantaneousEvent»
  | «Invalidation»
  | «Location»
  | «Organization»
  | «Person»
  | «Plan»
  | «PrimarySource»
  | «Quotation»
  | «Revision»
  | «Role»
  | «SoftwareAgent»
  | «Start»
  | «Usage»
  | «actedOnBehalfOf»
  | «activity»
  | «agent»
  | «alternateOf»
  | «aq»
  | «atLocation»
  | «atTime»
  | «category»
  | «component»
  | «constraints»
  | «definition»
  | «dm»
  | «editorialNote»
  | «editorsDefinition»
  | «endedAtTime»
  | «entity»
  | «generated»
  | «generatedAtTime»
  | «hadActivity»
  | «hadGeneration»
  | «hadMember»
  | «hadPlan»
  | «hadPrimarySource»
  | «hadRole»
  | «hadUsage»
  | «influenced»
  | «influencer»
  | «invalidated»
  | «invalidatedAtTime»
  | «inverse»
  | «n»
  | «order»
  | «qualifiedAssociation»
  | «qualifiedAttribution»
  | «qualifiedCommunication»
  | «qualifiedDelegation»
  | «qualifiedDerivation»
  | «qualifiedEnd»
  | «qualifiedForm»
  | «qualifiedGeneration»
  | «qualifiedInfluence»
  | «qualifiedInvalidation»
  | «qualifiedPrimarySource»
  | «qualifiedQuotation»
  | «qualifiedRevision»
  | «qualifiedStart»
  | «qualifiedUsage»
  | «sharesDefinitionWith»
  | «specializationOf»
  | «startedAtTime»
  | «todo»
  | «unqualifiedForm»
  | «used»
  | «value»
  | «wasAssociatedWith»
  | «wasAttributedTo»
  | «wasDerivedFrom»
  | «wasEndedBy»
  | «wasGeneratedBy»
  | «wasInfluencedBy»
  | «wasInformedBy»
  | «wasInvalidatedBy»
  | «wasQuotedFrom»
  | «wasRevisionOf»
  | «wasStartedBy»
deriving DecidableEq, Repr, Inhabited

/-- Local name of each PROV term. -/
def P.localName : P → String
  | .«Activity» => "Activity"
  | .«ActivityInfluence» => "ActivityInfluence"
  | .«Agent» => "Agent"
  | .«AgentInfluence» => "AgentInfluence"
  | .«Association» => "Association"
  | .«Attribution» => "Attribution"
  | .«Bundle» => "Bundle"
  | .«Collection» => "Collection"
  | .«Communication» => "Communication"
  | .«Delegation» => "Delegation"
  | .«Derivation» => "Derivation"
  | .«EmptyCollection» => "EmptyCollection"
  | .«End» => "End"
  | .«Entity» => "Entity"
  | .«EntityInfluence» => "EntityInfluence"
  | .«Generation» => "Generation"
  | .«Influence» => "Influence"
  | .«InstantaneousEvent» => "InstantaneousEvent"
  | .«Invalidation» => "Invalidation"
  | .«Location» => "Location"
  | .«Organization» => "Organization"
  | .«Person» => "Person"
  | .«Plan» => "Plan"
  | .«PrimarySource» => "PrimarySource"
  | .«Quotation» => "Quotation"
  | .«Revision» => "Revision"
  | .«Role» => "Role"
  | .«SoftwareAgent» => "SoftwareAgent"
  | .«Start» => "Start"
  | .«Usage» => "Usage"
  | .«actedOnBehalfOf» => "actedOnBehalfOf"
  | .«activity» => "activity"
  | .«agent» => "agent"
  | .«alternateOf» => "alternateOf"
  | .«aq» => "aq"
  | .«atLocation» => "atLocation"
  | .«atTime» => "atTime"
  | .«category» => "category"
  | .«component» => "component"
  | .«constraints» => "constraints"
  | .«definition» => "definition"
  | .«dm» => "dm"
  | .«editorialNote» => "editorialNote"
  | .«editorsDefinition» => "editorsDefinition"
  | .«endedAtTime» => "endedAtTime"
  | .«entity» => "entity"
  | .«generated» => "generated"
  | .«generatedAtTime» => "generatedAtTime"
  | .«hadActivity» => "hadActivity"
  | .«hadGeneration» => "hadGeneration"
  | .«hadMember» => "hadMember"
  | .«hadPlan» => "hadPlan"
  | .«hadPrimarySource» => "hadPrimarySource"
  | .«hadRole» => "hadRole"
  | .«hadUsage» => "hadUsage"
  | .«influenced» => "influenced"
  | .«influencer» => "influencer"
  | .«invalidated» => "invalidated"
  | .«invalidatedAtTime» => "invalidatedAtTime"
  | .«inverse» => "inverse"
  | .«n» => "n"
  | .«order» => "order"
  | .«qualifiedAssociation» => "qualifiedAssociation"
  | .«qualifiedAttribution» => "qualifiedAttribution"
  | .«qualifiedCommunication» => "qualifiedCommunication"
  | .«qualifiedDelegation» => "qualifiedDelegation"
  | .«qualifiedDerivation» => "qualifiedDerivation"
  | .«qualifiedEnd» => "qualifiedEnd"
  | .«qualifiedForm» => "qualifiedForm"
  | .«qualifiedGeneration» => "qualifiedGeneration"
  | .«qualifiedInfluence» => "qualifiedInfluence"
  | .«qualifiedInvalidation» => "qualifiedInvalidation"
  | .«qualifiedPrimarySource» => "qualifiedPrimarySource"
  | .«qualifiedQuotation» => "qualifiedQuotation"
  | .«qualifiedRevision» => "qualifiedRevision"
  | .«qualifiedStart» => "qualifiedStart"
  | .«qualifiedUsage» => "qualifiedUsage"
  | .«sharesDefinitionWith» => "sharesDefinitionWith"
  | .«specializationOf» => "specializationOf"
  | .«startedAtTime» => "startedAtTime"
  | .«todo» => "todo"
  | .«unqualifiedForm» => "unqualifiedForm"
  | .«used» => "used"
  | .«value» => "value"
  | .«wasAssociatedWith» => "wasAssociatedWith"
  | .«wasAttributedTo» => "wasAttributedTo"
  | .«wasDerivedFrom» => "wasDerivedFrom"
  | .«wasEndedBy» => "wasEndedBy"
  | .«wasGeneratedBy» => "wasGeneratedBy"
  | .«wasInfluencedBy» => "wasInfluencedBy"
  | .«wasInformedBy» => "wasInformedBy"
  | .«wasInvalidatedBy» => "wasInvalidatedBy"
  | .«wasQuotedFrom» => "wasQuotedFrom"
  | .«wasRevisionOf» => "wasRevisionOf"
  | .«wasStartedBy» => "wasStartedBy"

/-- All PROV terms. -/
def P.all : List P := [.«Activity», .«ActivityInfluence», .«Agent», .«AgentInfluence», .«Association», .«Attribution», .«Bundle», .«Collection», .«Communication», .«Delegation», .«Derivation», .«EmptyCollection», .«End», .«Entity», .«EntityInfluence», .«Generation», .«Influence», .«InstantaneousEvent», .«Invalidation», .«Location», .«Organization», .«Person», .«Plan», .«PrimarySource», .«Quotation», .«Revision», .«Role», .«SoftwareAgent», .«Start», .«Usage», .«actedOnBehalfOf», .«activity», .«agent», .«alternateOf», .«aq», .«atLocation», .«atTime», .«category», .«component», .«constraints», .«definition», .«dm», .«editorialNote», .«editorsDefinition», .«endedAtTime», .«entity», .«generated», .«generatedAtTime», .«hadActivity», .«hadGeneration», .«hadMember», .«hadPlan», .«hadPrimarySource», .«hadRole», .«hadUsage», .«influenced», .«influencer», .«invalidated», .«invalidatedAtTime», .«inverse», .«n», .«order», .«qualifiedAssociation», .«qualifiedAttribution», .«qualifiedCommunication», .«qualifiedDelegation», .«qualifiedDerivation», .«qualifiedEnd», .«qualifiedForm», .«qualifiedGeneration», .«qualifiedInfluence», .«qualifiedInvalidation», .«qualifiedPrimarySource», .«qualifiedQuotation», .«qualifiedRevision», .«qualifiedStart», .«qualifiedUsage», .«sharesDefinitionWith», .«specializationOf», .«startedAtTime», .«todo», .«unqualifiedForm», .«used», .«value», .«wasAssociatedWith», .«wasAttributedTo», .«wasDerivedFrom», .«wasEndedBy», .«wasGeneratedBy», .«wasInfluencedBy», .«wasInformedBy», .«wasInvalidatedBy», .«wasQuotedFrom», .«wasRevisionOf», .«wasStartedBy»]

/-- A name in the ontology: a PROV term or an external IRI (abbreviated `owl:Thing`,
`xsd:dateTime`, ... or a full IRI). -/
inductive Name where
  | prov (p : P)
  | ext (iri : String)
deriving DecidableEq, Repr, Inhabited

/-- The kind of an `rdf:type` declaration. -/
inductive DeclKind where
  | cls | objectProperty | datatypeProperty | annotationProperty | namedIndividual | ontology
deriving DecidableEq, Repr, Inhabited

/-- Class expressions occurring in the file: named classes, `owl:unionOf` lists, and the one
`owl:maxCardinality` restriction. -/
inductive CE where
  | named (n : Name)
  | union (ns : List Name)
  | maxCard (k : Nat) (p : Name)
deriving DecidableEq, Repr, Inhabited

/-- The logical axiom kinds occurring in the file. -/
inductive Axiom where
  | subClassOf (c : Name) (d : CE)
  | disjointWith (c d : Name)
  | subPropertyOf (p q : Name)
  | domain (p : Name) (c : CE)
  | range (p : Name) (c : CE)
  | inverseOf (p q : Name)
  | propertyChain (p : Name) (chain : List Name)
deriving DecidableEq, Repr, Inhabited

/-- Value of an annotation assertion. -/
inductive AnnValue where
  | name (n : Name)
  | str (s : String)
deriving DecidableEq, Repr, Inhabited

/-- A reified axiom annotation (`[] a owl:Axiom; owl:annotatedProperty p; owl:annotatedSource s;
owl:annotatedTarget t`). -/
structure AnnotatedAxiom where
  prop : Name
  source : Name
  target : CE
deriving DecidableEq, Repr, Inhabited

/-- Domain/range cell of Appendix B Table 5. -/
inductive RowCE where
  | cls (n : Name)
  | union
deriving DecidableEq, Repr, Inhabited

/-- Row of Appendix B Table 5. -/
structure InverseRow where
  domain : Option RowCE
  property : P
  inverseName : String
  range : Option RowCE
deriving DecidableEq, Repr, Inhabited

/-- Every `rdf:type` triple of prov-o.ttl with a named subject (106). -/
def declarations : List (Name × DeclKind) := [
  ((.ext "rdfs:comment"), .annotationProperty),
  ((.ext "rdfs:isDefinedBy"), .annotationProperty),
  ((.ext "rdfs:label"), .annotationProperty),
  ((.ext "rdfs:seeAlso"), .annotationProperty),
  ((.ext "owl:Thing"), .cls),
  ((.ext "owl:versionInfo"), .annotationProperty),
  ((.ext "http://www.w3.org/ns/prov#"), .ontology),
  ((.prov .«Activity»), .cls),
  ((.prov .«ActivityInfluence»), .cls),
  ((.prov .«Agent»), .cls),
  ((.prov .«AgentInfluence»), .cls),
  ((.prov .«Association»), .cls),
  ((.prov .«Attribution»), .cls),
  ((.prov .«Bundle»), .cls),
  ((.prov .«Collection»), .cls),
  ((.prov .«Communication»), .cls),
  ((.prov .«Delegation»), .cls),
  ((.prov .«Derivation»), .cls),
  ((.prov .«EmptyCollection»), .cls),
  ((.prov .«EmptyCollection»), .namedIndividual),
  ((.prov .«End»), .cls),
  ((.prov .«Entity»), .cls),
  ((.prov .«EntityInfluence»), .cls),
  ((.prov .«Generation»), .cls),
  ((.prov .«Influence»), .cls),
  ((.prov .«InstantaneousEvent»), .cls),
  ((.prov .«Invalidation»), .cls),
  ((.prov .«Location»), .cls),
  ((.prov .«Organization»), .cls),
  ((.prov .«Person»), .cls),
  ((.prov .«Plan»), .cls),
  ((.prov .«PrimarySource»), .cls),
  ((.prov .«Quotation»), .cls),
  ((.prov .«Revision»), .cls),
  ((.prov .«Role»), .cls),
  ((.prov .«SoftwareAgent»), .cls),
  ((.prov .«Start»), .cls),
  ((.prov .«Usage»), .cls),
  ((.prov .«actedOnBehalfOf»), .objectProperty),
  ((.prov .«activity»), .objectProperty),
  ((.prov .«agent»), .objectProperty),
  ((.prov .«alternateOf»), .objectProperty),
  ((.prov .«aq»), .annotationProperty),
  ((.prov .«atLocation»), .objectProperty),
  ((.prov .«atTime»), .datatypeProperty),
  ((.prov .«category»), .annotationProperty),
  ((.prov .«component»), .annotationProperty),
  ((.prov .«constraints»), .annotationProperty),
  ((.prov .«definition»), .annotationProperty),
  ((.prov .«dm»), .annotationProperty),
  ((.prov .«editorialNote»), .annotationProperty),
  ((.prov .«editorsDefinition»), .annotationProperty),
  ((.prov .«endedAtTime»), .datatypeProperty),
  ((.prov .«entity»), .objectProperty),
  ((.prov .«generated»), .objectProperty),
  ((.prov .«generatedAtTime»), .datatypeProperty),
  ((.prov .«hadActivity»), .objectProperty),
  ((.prov .«hadGeneration»), .objectProperty),
  ((.prov .«hadMember»), .objectProperty),
  ((.prov .«hadPlan»), .objectProperty),
  ((.prov .«hadPrimarySource»), .objectProperty),
  ((.prov .«hadRole»), .objectProperty),
  ((.prov .«hadUsage»), .objectProperty),
  ((.prov .«influenced»), .objectProperty),
  ((.prov .«influencer»), .objectProperty),
  ((.prov .«invalidated»), .objectProperty),
  ((.prov .«invalidatedAtTime»), .datatypeProperty),
  ((.prov .«inverse»), .annotationProperty),
  ((.prov .«n»), .annotationProperty),
  ((.prov .«order»), .annotationProperty),
  ((.prov .«qualifiedAssociation»), .objectProperty),
  ((.prov .«qualifiedAttribution»), .objectProperty),
  ((.prov .«qualifiedCommunication»), .objectProperty),
  ((.prov .«qualifiedDelegation»), .objectProperty),
  ((.prov .«qualifiedDerivation»), .objectProperty),
  ((.prov .«qualifiedEnd»), .objectProperty),
  ((.prov .«qualifiedForm»), .annotationProperty),
  ((.prov .«qualifiedGeneration»), .objectProperty),
  ((.prov .«qualifiedInfluence»), .objectProperty),
  ((.prov .«qualifiedInvalidation»), .objectProperty),
  ((.prov .«qualifiedPrimarySource»), .objectProperty),
  ((.prov .«qualifiedQuotation»), .objectProperty),
  ((.prov .«qualifiedRevision»), .objectProperty),
  ((.prov .«qualifiedStart»), .objectProperty),
  ((.prov .«qualifiedUsage»), .objectProperty),
  ((.prov .«sharesDefinitionWith»), .annotationProperty),
  ((.prov .«specializationOf»), .annotationProperty),
  ((.prov .«specializationOf»), .objectProperty),
  ((.prov .«startedAtTime»), .datatypeProperty),
  ((.prov .«todo»), .annotationProperty),
  ((.prov .«unqualifiedForm»), .annotationProperty),
  ((.prov .«used»), .objectProperty),
  ((.prov .«value»), .datatypeProperty),
  ((.prov .«wasAssociatedWith»), .objectProperty),
  ((.prov .«wasAttributedTo»), .objectProperty),
  ((.prov .«wasDerivedFrom»), .objectProperty),
  ((.prov .«wasEndedBy»), .objectProperty),
  ((.prov .«wasGeneratedBy»), .objectProperty),
  ((.prov .«wasInfluencedBy»), .objectProperty),
  ((.prov .«wasInformedBy»), .objectProperty),
  ((.prov .«wasInvalidatedBy»), .objectProperty),
  ((.prov .«wasQuotedFrom»), .objectProperty),
  ((.prov .«wasRevisionOf»), .annotationProperty),
  ((.prov .«wasRevisionOf»), .objectProperty),
  ((.prov .«wasStartedBy»), .objectProperty),
  ((.ext "http://www.w3.org/ns/prov-o#"), .ontology) ]

/-- Every logical axiom of prov-o.ttl (189): subClassOf, disjointWith, subPropertyOf, domain, range, inverseOf, propertyChainAxiom. -/
def axioms : List Axiom := [
  .disjointWith (.prov .«Activity») (.prov .«Entity»),
  .subClassOf (.prov .«ActivityInfluence») (.named (.prov .«Influence»)),
  .subClassOf (.prov .«ActivityInfluence») (.maxCard 0 (.prov .«hadActivity»)),
  .disjointWith (.prov .«ActivityInfluence») (.prov .«EntityInfluence»),
  .disjointWith (.prov .«Agent») (.prov .«InstantaneousEvent»),
  .subClassOf (.prov .«AgentInfluence») (.named (.prov .«Influence»)),
  .subClassOf (.prov .«Association») (.named (.prov .«AgentInfluence»)),
  .subClassOf (.prov .«Attribution») (.named (.prov .«AgentInfluence»)),
  .subClassOf (.prov .«Bundle») (.named (.prov .«Entity»)),
  .subClassOf (.prov .«Collection») (.named (.prov .«Entity»)),
  .subClassOf (.prov .«Communication») (.named (.prov .«ActivityInfluence»)),
  .subClassOf (.prov .«Delegation») (.named (.prov .«AgentInfluence»)),
  .subClassOf (.prov .«Derivation») (.named (.prov .«EntityInfluence»)),
  .subClassOf (.prov .«EmptyCollection») (.named (.prov .«Collection»)),
  .subClassOf (.prov .«End») (.named (.prov .«EntityInfluence»)),
  .subClassOf (.prov .«End») (.named (.prov .«InstantaneousEvent»)),
  .disjointWith (.prov .«Entity») (.prov .«InstantaneousEvent»),
  .subClassOf (.prov .«EntityInfluence») (.named (.prov .«Influence»)),
  .subClassOf (.prov .«Generation») (.named (.prov .«ActivityInfluence»)),
  .subClassOf (.prov .«Generation») (.named (.prov .«InstantaneousEvent»)),
  .subClassOf (.prov .«Invalidation») (.named (.prov .«ActivityInfluence»)),
  .subClassOf (.prov .«Invalidation») (.named (.prov .«InstantaneousEvent»)),
  .subClassOf (.prov .«Organization») (.named (.prov .«Agent»)),
  .subClassOf (.prov .«Person») (.named (.prov .«Agent»)),
  .subClassOf (.prov .«Plan») (.named (.prov .«Entity»)),
  .subClassOf (.prov .«PrimarySource») (.named (.prov .«Derivation»)),
  .subClassOf (.prov .«Quotation») (.named (.prov .«Derivation»)),
  .subClassOf (.prov .«Revision») (.named (.prov .«Derivation»)),
  .subClassOf (.prov .«SoftwareAgent») (.named (.prov .«Agent»)),
  .subClassOf (.prov .«Start») (.named (.prov .«EntityInfluence»)),
  .subClassOf (.prov .«Start») (.named (.prov .«InstantaneousEvent»)),
  .subClassOf (.prov .«Usage») (.named (.prov .«EntityInfluence»)),
  .subClassOf (.prov .«Usage») (.named (.prov .«InstantaneousEvent»)),
  .domain (.prov .«actedOnBehalfOf») (.named (.prov .«Agent»)),
  .range (.prov .«actedOnBehalfOf») (.named (.prov .«Agent»)),
  .subPropertyOf (.prov .«actedOnBehalfOf») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«actedOnBehalfOf») [(.prov .«qualifiedDelegation»), (.prov .«agent»)],
  .domain (.prov .«activity») (.named (.prov .«ActivityInfluence»)),
  .range (.prov .«activity») (.named (.prov .«Activity»)),
  .subPropertyOf (.prov .«activity») (.prov .«influencer»),
  .domain (.prov .«agent») (.named (.prov .«AgentInfluence»)),
  .range (.prov .«agent») (.named (.prov .«Agent»)),
  .subPropertyOf (.prov .«agent») (.prov .«influencer»),
  .domain (.prov .«alternateOf») (.named (.prov .«Entity»)),
  .range (.prov .«alternateOf») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«aq») (.ext "rdfs:seeAlso"),
  .domain (.prov .«atLocation») (.union [(.prov .«Activity»), (.prov .«Agent»), (.prov .«Entity»), (.prov .«InstantaneousEvent»)]),
  .range (.prov .«atLocation») (.named (.prov .«Location»)),
  .domain (.prov .«atTime») (.named (.prov .«InstantaneousEvent»)),
  .range (.prov .«atTime») (.named (.ext "xsd:dateTime")),
  .subPropertyOf (.prov .«constraints») (.ext "rdfs:seeAlso"),
  .subPropertyOf (.prov .«dm») (.ext "rdfs:seeAlso"),
  .subPropertyOf (.prov .«editorsDefinition») (.prov .«definition»),
  .domain (.prov .«endedAtTime») (.named (.prov .«Activity»)),
  .range (.prov .«endedAtTime») (.named (.ext "xsd:dateTime")),
  .domain (.prov .«entity») (.named (.prov .«EntityInfluence»)),
  .range (.prov .«entity») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«entity») (.prov .«influencer»),
  .domain (.prov .«generated») (.named (.prov .«Activity»)),
  .range (.prov .«generated») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«generated») (.prov .«influenced»),
  .inverseOf (.prov .«generated») (.prov .«wasGeneratedBy»),
  .domain (.prov .«generatedAtTime») (.named (.prov .«Entity»)),
  .range (.prov .«generatedAtTime») (.named (.ext "xsd:dateTime")),
  .domain (.prov .«hadActivity») (.named (.prov .«Influence»)),
  .domain (.prov .«hadActivity») (.union [(.prov .«Delegation»), (.prov .«Derivation»), (.prov .«End»), (.prov .«Start»)]),
  .range (.prov .«hadActivity») (.named (.prov .«Activity»)),
  .domain (.prov .«hadGeneration») (.named (.prov .«Derivation»)),
  .range (.prov .«hadGeneration») (.named (.prov .«Generation»)),
  .domain (.prov .«hadMember») (.named (.prov .«Collection»)),
  .range (.prov .«hadMember») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«hadMember») (.prov .«wasInfluencedBy»),
  .domain (.prov .«hadPlan») (.named (.prov .«Association»)),
  .range (.prov .«hadPlan») (.named (.prov .«Plan»)),
  .domain (.prov .«hadPrimarySource») (.named (.prov .«Entity»)),
  .range (.prov .«hadPrimarySource») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«hadPrimarySource») (.prov .«wasDerivedFrom»),
  .propertyChain (.prov .«hadPrimarySource») [(.prov .«qualifiedPrimarySource»), (.prov .«entity»)],
  .domain (.prov .«hadRole») (.named (.prov .«Influence»)),
  .domain (.prov .«hadRole») (.union [(.prov .«Association»), (.prov .«InstantaneousEvent»)]),
  .range (.prov .«hadRole») (.named (.prov .«Role»)),
  .domain (.prov .«hadUsage») (.named (.prov .«Derivation»)),
  .range (.prov .«hadUsage») (.named (.prov .«Usage»)),
  .inverseOf (.prov .«influenced») (.prov .«wasInfluencedBy»),
  .domain (.prov .«influencer») (.named (.prov .«Influence»)),
  .range (.prov .«influencer») (.named (.ext "owl:Thing")),
  .domain (.prov .«invalidated») (.named (.prov .«Activity»)),
  .range (.prov .«invalidated») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«invalidated») (.prov .«influenced»),
  .inverseOf (.prov .«invalidated») (.prov .«wasInvalidatedBy»),
  .domain (.prov .«invalidatedAtTime») (.named (.prov .«Entity»)),
  .range (.prov .«invalidatedAtTime») (.named (.ext "xsd:dateTime")),
  .subPropertyOf (.prov .«n») (.ext "rdfs:seeAlso"),
  .domain (.prov .«qualifiedAssociation») (.named (.prov .«Activity»)),
  .range (.prov .«qualifiedAssociation») (.named (.prov .«Association»)),
  .subPropertyOf (.prov .«qualifiedAssociation») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedAttribution») (.named (.prov .«Entity»)),
  .range (.prov .«qualifiedAttribution») (.named (.prov .«Attribution»)),
  .subPropertyOf (.prov .«qualifiedAttribution») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedCommunication») (.named (.prov .«Activity»)),
  .range (.prov .«qualifiedCommunication») (.named (.prov .«Communication»)),
  .subPropertyOf (.prov .«qualifiedCommunication») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedDelegation») (.named (.prov .«Agent»)),
  .range (.prov .«qualifiedDelegation») (.named (.prov .«Delegation»)),
  .subPropertyOf (.prov .«qualifiedDelegation») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedDerivation») (.named (.prov .«Entity»)),
  .range (.prov .«qualifiedDerivation») (.named (.prov .«Derivation»)),
  .subPropertyOf (.prov .«qualifiedDerivation») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedEnd») (.named (.prov .«Activity»)),
  .range (.prov .«qualifiedEnd») (.named (.prov .«End»)),
  .subPropertyOf (.prov .«qualifiedEnd») (.prov .«qualifiedInfluence»),
  .subPropertyOf (.prov .«qualifiedForm») (.ext "rdfs:seeAlso"),
  .domain (.prov .«qualifiedGeneration») (.named (.prov .«Entity»)),
  .range (.prov .«qualifiedGeneration») (.named (.prov .«Generation»)),
  .subPropertyOf (.prov .«qualifiedGeneration») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedInfluence») (.union [(.prov .«Activity»), (.prov .«Agent»), (.prov .«Entity»)]),
  .range (.prov .«qualifiedInfluence») (.named (.prov .«Influence»)),
  .domain (.prov .«qualifiedInvalidation») (.named (.prov .«Entity»)),
  .range (.prov .«qualifiedInvalidation») (.named (.prov .«Invalidation»)),
  .subPropertyOf (.prov .«qualifiedInvalidation») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedPrimarySource») (.named (.prov .«Entity»)),
  .range (.prov .«qualifiedPrimarySource») (.named (.prov .«PrimarySource»)),
  .subPropertyOf (.prov .«qualifiedPrimarySource») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedQuotation») (.named (.prov .«Entity»)),
  .range (.prov .«qualifiedQuotation») (.named (.prov .«Quotation»)),
  .subPropertyOf (.prov .«qualifiedQuotation») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedRevision») (.named (.prov .«Entity»)),
  .range (.prov .«qualifiedRevision») (.named (.prov .«Revision»)),
  .subPropertyOf (.prov .«qualifiedRevision») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedStart») (.named (.prov .«Activity»)),
  .range (.prov .«qualifiedStart») (.named (.prov .«Start»)),
  .subPropertyOf (.prov .«qualifiedStart») (.prov .«qualifiedInfluence»),
  .domain (.prov .«qualifiedUsage») (.named (.prov .«Activity»)),
  .range (.prov .«qualifiedUsage») (.named (.prov .«Usage»)),
  .subPropertyOf (.prov .«qualifiedUsage») (.prov .«qualifiedInfluence»),
  .subPropertyOf (.prov .«sharesDefinitionWith») (.ext "rdfs:seeAlso"),
  .domain (.prov .«specializationOf») (.named (.prov .«Entity»)),
  .range (.prov .«specializationOf») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«specializationOf») (.prov .«alternateOf»),
  .domain (.prov .«startedAtTime») (.named (.prov .«Activity»)),
  .range (.prov .«startedAtTime») (.named (.ext "xsd:dateTime")),
  .subPropertyOf (.prov .«unqualifiedForm») (.ext "rdfs:seeAlso"),
  .domain (.prov .«used») (.named (.prov .«Activity»)),
  .range (.prov .«used») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«used») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«used») [(.prov .«qualifiedUsage»), (.prov .«entity»)],
  .domain (.prov .«value») (.named (.prov .«Entity»)),
  .domain (.prov .«wasAssociatedWith») (.named (.prov .«Activity»)),
  .range (.prov .«wasAssociatedWith») (.named (.prov .«Agent»)),
  .subPropertyOf (.prov .«wasAssociatedWith») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«wasAssociatedWith») [(.prov .«qualifiedAssociation»), (.prov .«agent»)],
  .domain (.prov .«wasAttributedTo») (.named (.prov .«Entity»)),
  .range (.prov .«wasAttributedTo») (.named (.prov .«Agent»)),
  .subPropertyOf (.prov .«wasAttributedTo») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«wasAttributedTo») [(.prov .«qualifiedAttribution»), (.prov .«agent»)],
  .domain (.prov .«wasDerivedFrom») (.named (.prov .«Entity»)),
  .range (.prov .«wasDerivedFrom») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«wasDerivedFrom») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«wasDerivedFrom») [(.prov .«qualifiedDerivation»), (.prov .«entity»)],
  .domain (.prov .«wasEndedBy») (.named (.prov .«Activity»)),
  .range (.prov .«wasEndedBy») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«wasEndedBy») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«wasEndedBy») [(.prov .«qualifiedEnd»), (.prov .«entity»)],
  .domain (.prov .«wasGeneratedBy») (.named (.prov .«Entity»)),
  .range (.prov .«wasGeneratedBy») (.named (.prov .«Activity»)),
  .subPropertyOf (.prov .«wasGeneratedBy») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«wasGeneratedBy») [(.prov .«qualifiedGeneration»), (.prov .«activity»)],
  .domain (.prov .«wasInfluencedBy») (.union [(.prov .«Activity»), (.prov .«Agent»), (.prov .«Entity»)]),
  .range (.prov .«wasInfluencedBy») (.union [(.prov .«Activity»), (.prov .«Agent»), (.prov .«Entity»)]),
  .domain (.prov .«wasInformedBy») (.named (.prov .«Activity»)),
  .range (.prov .«wasInformedBy») (.named (.prov .«Activity»)),
  .subPropertyOf (.prov .«wasInformedBy») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«wasInformedBy») [(.prov .«qualifiedCommunication»), (.prov .«activity»)],
  .domain (.prov .«wasInvalidatedBy») (.named (.prov .«Entity»)),
  .range (.prov .«wasInvalidatedBy») (.named (.prov .«Activity»)),
  .subPropertyOf (.prov .«wasInvalidatedBy») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«wasInvalidatedBy») [(.prov .«qualifiedInvalidation»), (.prov .«activity»)],
  .domain (.prov .«wasQuotedFrom») (.named (.prov .«Entity»)),
  .range (.prov .«wasQuotedFrom») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«wasQuotedFrom») (.prov .«wasDerivedFrom»),
  .propertyChain (.prov .«wasQuotedFrom») [(.prov .«qualifiedQuotation»), (.prov .«entity»)],
  .domain (.prov .«wasRevisionOf») (.named (.prov .«Entity»)),
  .range (.prov .«wasRevisionOf») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«wasRevisionOf») (.prov .«wasDerivedFrom»),
  .propertyChain (.prov .«wasRevisionOf») [(.prov .«qualifiedRevision»), (.prov .«entity»)],
  .domain (.prov .«wasStartedBy») (.named (.prov .«Activity»)),
  .range (.prov .«wasStartedBy») (.named (.prov .«Entity»)),
  .subPropertyOf (.prov .«wasStartedBy») (.prov .«wasInfluencedBy»),
  .propertyChain (.prov .«wasStartedBy») [(.prov .«qualifiedStart»), (.prov .«entity»)] ]

/-- Every assertion of the structural PROV annotation properties (357): category, component, inverse, qualifiedForm, unqualifiedForm, sharesDefinitionWith, order, todo, dm, n, constraints, aq. -/
def annotations : List (Name × P × AnnValue) := [
  ((.prov .«Activity»), .«category», (.str "starting-point")),
  ((.prov .«Activity»), .«component», (.str "entities-activities")),
  ((.prov .«Activity»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«Activity»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-Activity")),
  ((.prov .«Activity»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Activity")),
  ((.prov .«ActivityInfluence»), .«category», (.str "qualified")),
  ((.prov .«Agent»), .«category», (.str "starting-point")),
  ((.prov .«Agent»), .«component», (.str "agents-responsibility")),
  ((.prov .«Agent»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-agent")),
  ((.prov .«Agent»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Agent")),
  ((.prov .«AgentInfluence»), .«category», (.str "qualified")),
  ((.prov .«Association»), .«category», (.str "qualified")),
  ((.prov .«Association»), .«component», (.str "agents-responsibility")),
  ((.prov .«Association»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-Association")),
  ((.prov .«Association»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Association")),
  ((.prov .«Association»), .«unqualifiedForm», (.name (.prov .«wasAssociatedWith»))),
  ((.prov .«Attribution»), .«category», (.str "qualified")),
  ((.prov .«Attribution»), .«component», (.str "agents-responsibility")),
  ((.prov .«Attribution»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«Attribution»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-attribution")),
  ((.prov .«Attribution»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-attribution")),
  ((.prov .«Attribution»), .«unqualifiedForm», (.name (.prov .«wasAttributedTo»))),
  ((.prov .«Bundle»), .«category», (.str "expanded")),
  ((.prov .«Bundle»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-bundle-entity")),
  ((.prov .«Bundle»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-bundle-declaration")),
  ((.prov .«Collection»), .«category», (.str "expanded")),
  ((.prov .«Collection»), .«component», (.str "collections")),
  ((.prov .«Collection»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-collection")),
  ((.prov .«Communication»), .«category», (.str "qualified")),
  ((.prov .«Communication»), .«component», (.str "entities-activities")),
  ((.prov .«Communication»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«Communication»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-Communication")),
  ((.prov .«Communication»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-wasInformedBy")),
  ((.prov .«Communication»), .«unqualifiedForm», (.name (.prov .«wasInformedBy»))),
  ((.prov .«Delegation»), .«category», (.str "qualified")),
  ((.prov .«Delegation»), .«component», (.str "agents-responsibility")),
  ((.prov .«Delegation»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-delegation")),
  ((.prov .«Delegation»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-delegation")),
  ((.prov .«Delegation»), .«unqualifiedForm», (.name (.prov .«actedOnBehalfOf»))),
  ((.prov .«Derivation»), .«category», (.str "qualified")),
  ((.prov .«Derivation»), .«component», (.str "derivations")),
  ((.prov .«Derivation»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«Derivation»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-Derivation")),
  ((.prov .«Derivation»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#Derivation-Relation")),
  ((.prov .«Derivation»), .«unqualifiedForm», (.name (.prov .«wasDerivedFrom»))),
  ((.prov .«EmptyCollection»), .«category», (.str "expanded")),
  ((.prov .«EmptyCollection»), .«component», (.str "collections")),
  ((.prov .«End»), .«category», (.str "qualified")),
  ((.prov .«End»), .«component», (.str "entities-activities")),
  ((.prov .«End»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«End»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-End")),
  ((.prov .«End»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-End")),
  ((.prov .«End»), .«unqualifiedForm», (.name (.prov .«wasEndedBy»))),
  ((.prov .«Entity»), .«category», (.str "starting-point")),
  ((.prov .«Entity»), .«component», (.str "entities-activities")),
  ((.prov .«Entity»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«Entity»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-entity")),
  ((.prov .«Entity»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Entity")),
  ((.prov .«EntityInfluence»), .«category», (.str "qualified")),
  ((.prov .«Generation»), .«category», (.str "qualified")),
  ((.prov .«Generation»), .«component», (.str "entities-activities")),
  ((.prov .«Generation»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«Generation»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-Generation")),
  ((.prov .«Generation»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Generation")),
  ((.prov .«Generation»), .«unqualifiedForm», (.name (.prov .«wasGeneratedBy»))),
  ((.prov .«Influence»), .«category», (.str "qualified")),
  ((.prov .«Influence»), .«component», (.str "derivations")),
  ((.prov .«Influence»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-influence")),
  ((.prov .«Influence»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-influence")),
  ((.prov .«Influence»), .«unqualifiedForm», (.name (.prov .«wasInfluencedBy»))),
  ((.prov .«InstantaneousEvent»), .«category», (.str "qualified")),
  ((.prov .«InstantaneousEvent»), .«component», (.str "entities-activities")),
  ((.prov .«InstantaneousEvent»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#dfn-event")),
  ((.prov .«Invalidation»), .«category», (.str "qualified")),
  ((.prov .«Invalidation»), .«component», (.str "entities-activities")),
  ((.prov .«Invalidation»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«Invalidation»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-Invalidation")),
  ((.prov .«Invalidation»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Invalidation")),
  ((.prov .«Invalidation»), .«unqualifiedForm», (.name (.prov .«wasInvalidatedBy»))),
  ((.prov .«Location»), .«category», (.str "expanded")),
  ((.prov .«Location»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-attribute-location")),
  ((.prov .«Location»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-attribute")),
  ((.prov .«Organization»), .«category», (.str "expanded")),
  ((.prov .«Organization»), .«component», (.str "agents-responsibility")),
  ((.prov .«Organization»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-agent")),
  ((.prov .«Organization»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-types")),
  ((.prov .«Person»), .«category», (.str "expanded")),
  ((.prov .«Person»), .«component», (.str "agents-responsibility")),
  ((.prov .«Person»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-agent")),
  ((.prov .«Person»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-types")),
  ((.prov .«Plan»), .«category», (.str "expanded")),
  ((.prov .«Plan»), .«category», (.str "qualified")),
  ((.prov .«Plan»), .«component», (.str "agents-responsibility")),
  ((.prov .«Plan»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-Association")),
  ((.prov .«Plan»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Association")),
  ((.prov .«PrimarySource»), .«category», (.str "qualified")),
  ((.prov .«PrimarySource»), .«component», (.str "derivations")),
  ((.prov .«PrimarySource»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-primary-source")),
  ((.prov .«PrimarySource»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-original-source")),
  ((.prov .«PrimarySource»), .«unqualifiedForm», (.name (.prov .«hadPrimarySource»))),
  ((.prov .«Quotation»), .«category», (.str "qualified")),
  ((.prov .«Quotation»), .«component», (.str "derivations")),
  ((.prov .«Quotation»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-quotation")),
  ((.prov .«Quotation»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-quotation")),
  ((.prov .«Quotation»), .«unqualifiedForm», (.name (.prov .«wasQuotedFrom»))),
  ((.prov .«Revision»), .«category», (.str "qualified")),
  ((.prov .«Revision»), .«component», (.str "derivations")),
  ((.prov .«Revision»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-revision")),
  ((.prov .«Revision»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Revision")),
  ((.prov .«Revision»), .«unqualifiedForm», (.name (.prov .«wasRevisionOf»))),
  ((.prov .«Role»), .«category», (.str "qualified")),
  ((.prov .«Role»), .«component», (.str "agents-responsibility")),
  ((.prov .«Role»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-attribute-role")),
  ((.prov .«Role»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-attribute")),
  ((.prov .«SoftwareAgent»), .«category», (.str "expanded")),
  ((.prov .«SoftwareAgent»), .«component», (.str "agents-responsibility")),
  ((.prov .«SoftwareAgent»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-agent")),
  ((.prov .«SoftwareAgent»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-types")),
  ((.prov .«Start»), .«category», (.str "qualified")),
  ((.prov .«Start»), .«component», (.str "entities-activities")),
  ((.prov .«Start»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«Start»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-Start")),
  ((.prov .«Start»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Start")),
  ((.prov .«Start»), .«unqualifiedForm», (.name (.prov .«wasStartedBy»))),
  ((.prov .«Usage»), .«category», (.str "qualified")),
  ((.prov .«Usage»), .«component», (.str "entities-activities")),
  ((.prov .«Usage»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«Usage»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-Usage")),
  ((.prov .«Usage»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-Usage")),
  ((.prov .«Usage»), .«unqualifiedForm», (.name (.prov .«used»))),
  ((.prov .«actedOnBehalfOf»), .«category», (.str "starting-point")),
  ((.prov .«actedOnBehalfOf»), .«component», (.str "agents-responsibility")),
  ((.prov .«actedOnBehalfOf»), .«inverse», (.str "hadDelegate")),
  ((.prov .«actedOnBehalfOf»), .«qualifiedForm», (.name (.prov .«Delegation»))),
  ((.prov .«actedOnBehalfOf»), .«qualifiedForm», (.name (.prov .«qualifiedDelegation»))),
  ((.prov .«activity»), .«category», (.str "qualified")),
  ((.prov .«activity»), .«inverse», (.str "activityOfInfluence")),
  ((.prov .«agent»), .«category», (.str "qualified")),
  ((.prov .«agent»), .«inverse», (.str "agentOfInfluence")),
  ((.prov .«alternateOf»), .«category», (.str "expanded")),
  ((.prov .«alternateOf»), .«component», (.str "alternate")),
  ((.prov .«alternateOf»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«alternateOf»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-alternate")),
  ((.prov .«alternateOf»), .«inverse», (.str "alternateOf")),
  ((.prov .«alternateOf»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-alternate")),
  ((.prov .«atLocation»), .«category», (.str "expanded")),
  ((.prov .«atLocation»), .«inverse», (.str "locationOf")),
  ((.prov .«atLocation»), .«sharesDefinitionWith», (.name (.prov .«Location»))),
  ((.prov .«atTime»), .«category», (.str "qualified")),
  ((.prov .«atTime»), .«component», (.str "entities-activities")),
  ((.prov .«atTime»), .«sharesDefinitionWith», (.name (.prov .«InstantaneousEvent»))),
  ((.prov .«atTime»), .«unqualifiedForm», (.name (.prov .«endedAtTime»))),
  ((.prov .«atTime»), .«unqualifiedForm», (.name (.prov .«generatedAtTime»))),
  ((.prov .«atTime»), .«unqualifiedForm», (.name (.prov .«invalidatedAtTime»))),
  ((.prov .«atTime»), .«unqualifiedForm», (.name (.prov .«startedAtTime»))),
  ((.prov .«endedAtTime»), .«category», (.str "starting-point")),
  ((.prov .«endedAtTime»), .«component», (.str "entities-activities")),
  ((.prov .«endedAtTime»), .«qualifiedForm», (.name (.prov .«End»))),
  ((.prov .«endedAtTime»), .«qualifiedForm», (.name (.prov .«atTime»))),
  ((.prov .«entity»), .«category», (.str "qualified")),
  ((.prov .«entity»), .«inverse», (.str "entityOfInfluence")),
  ((.prov .«generated»), .«category», (.str "expanded")),
  ((.prov .«generated»), .«component», (.str "entities-activities")),
  ((.prov .«generated»), .«inverse», (.str "wasGeneratedBy")),
  ((.prov .«generated»), .«sharesDefinitionWith», (.name (.prov .«Generation»))),
  ((.prov .«generatedAtTime»), .«category», (.str "expanded")),
  ((.prov .«generatedAtTime»), .«component», (.str "entities-activities")),
  ((.prov .«generatedAtTime»), .«qualifiedForm», (.name (.prov .«Generation»))),
  ((.prov .«generatedAtTime»), .«qualifiedForm», (.name (.prov .«atTime»))),
  ((.prov .«hadActivity»), .«category», (.str "qualified")),
  ((.prov .«hadActivity»), .«component», (.str "derivations")),
  ((.prov .«hadActivity»), .«inverse», (.str "wasActivityOfInfluence")),
  ((.prov .«hadActivity»), .«sharesDefinitionWith», (.name (.prov .«Activity»))),
  ((.prov .«hadGeneration»), .«category», (.str "qualified")),
  ((.prov .«hadGeneration»), .«component», (.str "derivations")),
  ((.prov .«hadGeneration»), .«inverse», (.str "generatedAsDerivation")),
  ((.prov .«hadGeneration»), .«sharesDefinitionWith», (.name (.prov .«Generation»))),
  ((.prov .«hadMember»), .«category», (.str "expanded")),
  ((.prov .«hadMember»), .«component», (.str "expanded")),
  ((.prov .«hadMember»), .«inverse», (.str "wasMemberOf")),
  ((.prov .«hadMember»), .«sharesDefinitionWith», (.name (.prov .«Collection»))),
  ((.prov .«hadPlan»), .«category», (.str "qualified")),
  ((.prov .«hadPlan»), .«component», (.str "agents-responsibility")),
  ((.prov .«hadPlan»), .«inverse», (.str "wasPlanOf")),
  ((.prov .«hadPlan»), .«sharesDefinitionWith», (.name (.prov .«Plan»))),
  ((.prov .«hadPrimarySource»), .«category», (.str "expanded")),
  ((.prov .«hadPrimarySource»), .«component», (.str "derivations")),
  ((.prov .«hadPrimarySource»), .«inverse», (.str "wasPrimarySourceOf")),
  ((.prov .«hadPrimarySource»), .«qualifiedForm», (.name (.prov .«PrimarySource»))),
  ((.prov .«hadPrimarySource»), .«qualifiedForm», (.name (.prov .«qualifiedPrimarySource»))),
  ((.prov .«hadRole»), .«category», (.str "qualified")),
  ((.prov .«hadRole»), .«component», (.str "agents-responsibility")),
  ((.prov .«hadRole»), .«inverse», (.str "wasRoleIn")),
  ((.prov .«hadRole»), .«sharesDefinitionWith», (.name (.prov .«Role»))),
  ((.prov .«hadUsage»), .«category», (.str "qualified")),
  ((.prov .«hadUsage»), .«component», (.str "derivations")),
  ((.prov .«hadUsage»), .«inverse», (.str "wasUsedInDerivation")),
  ((.prov .«hadUsage»), .«sharesDefinitionWith», (.name (.prov .«Usage»))),
  ((.prov .«influenced»), .«category», (.str "expanded")),
  ((.prov .«influenced»), .«component», (.str "agents-responsibility")),
  ((.prov .«influenced»), .«inverse», (.str "wasInfluencedBy")),
  ((.prov .«influenced»), .«sharesDefinitionWith», (.name (.prov .«Influence»))),
  ((.prov .«influencer»), .«category», (.str "qualified")),
  ((.prov .«influencer»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-influence")),
  ((.prov .«influencer»), .«inverse», (.str "hadInfluence")),
  ((.prov .«invalidated»), .«category», (.str "expanded")),
  ((.prov .«invalidated»), .«component», (.str "entities-activities")),
  ((.prov .«invalidated»), .«inverse», (.str "wasInvalidatedBy")),
  ((.prov .«invalidated»), .«sharesDefinitionWith», (.name (.prov .«Invalidation»))),
  ((.prov .«invalidatedAtTime»), .«category», (.str "expanded")),
  ((.prov .«invalidatedAtTime»), .«component», (.str "entities-activities")),
  ((.prov .«invalidatedAtTime»), .«qualifiedForm», (.name (.prov .«Invalidation»))),
  ((.prov .«invalidatedAtTime»), .«qualifiedForm», (.name (.prov .«atTime»))),
  ((.prov .«qualifiedAssociation»), .«category», (.str "qualified")),
  ((.prov .«qualifiedAssociation»), .«component», (.str "agents-responsibility")),
  ((.prov .«qualifiedAssociation»), .«inverse», (.str "qualifiedAssociationOf")),
  ((.prov .«qualifiedAssociation»), .«sharesDefinitionWith», (.name (.prov .«Association»))),
  ((.prov .«qualifiedAssociation»), .«unqualifiedForm», (.name (.prov .«wasAssociatedWith»))),
  ((.prov .«qualifiedAttribution»), .«category», (.str "qualified")),
  ((.prov .«qualifiedAttribution»), .«component», (.str "agents-responsibility")),
  ((.prov .«qualifiedAttribution»), .«inverse», (.str "qualifiedAttributionOf")),
  ((.prov .«qualifiedAttribution»), .«sharesDefinitionWith», (.name (.prov .«Attribution»))),
  ((.prov .«qualifiedAttribution»), .«unqualifiedForm», (.name (.prov .«wasAttributedTo»))),
  ((.prov .«qualifiedCommunication»), .«category», (.str "qualified")),
  ((.prov .«qualifiedCommunication»), .«component», (.str "entities-activities")),
  ((.prov .«qualifiedCommunication»), .«inverse», (.str "qualifiedCommunicationOf")),
  ((.prov .«qualifiedCommunication»), .«qualifiedForm», (.name (.prov .«Communication»))),
  ((.prov .«qualifiedCommunication»), .«sharesDefinitionWith», (.name (.prov .«Communication»))),
  ((.prov .«qualifiedDelegation»), .«category», (.str "qualified")),
  ((.prov .«qualifiedDelegation»), .«component», (.str "agents-responsibility")),
  ((.prov .«qualifiedDelegation»), .«inverse», (.str "qualifiedDelegationOf")),
  ((.prov .«qualifiedDelegation»), .«sharesDefinitionWith», (.name (.prov .«Delegation»))),
  ((.prov .«qualifiedDelegation»), .«unqualifiedForm», (.name (.prov .«actedOnBehalfOf»))),
  ((.prov .«qualifiedDerivation»), .«category», (.str "qualified")),
  ((.prov .«qualifiedDerivation»), .«component», (.str "derivations")),
  ((.prov .«qualifiedDerivation»), .«inverse», (.str "qualifiedDerivationOf")),
  ((.prov .«qualifiedDerivation»), .«sharesDefinitionWith», (.name (.prov .«Derivation»))),
  ((.prov .«qualifiedDerivation»), .«unqualifiedForm», (.name (.prov .«wasDerivedFrom»))),
  ((.prov .«qualifiedEnd»), .«category», (.str "qualified")),
  ((.prov .«qualifiedEnd»), .«component», (.str "entities-activities")),
  ((.prov .«qualifiedEnd»), .«inverse», (.str "qualifiedEndOf")),
  ((.prov .«qualifiedEnd»), .«sharesDefinitionWith», (.name (.prov .«End»))),
  ((.prov .«qualifiedEnd»), .«unqualifiedForm», (.name (.prov .«wasEndedBy»))),
  ((.prov .«qualifiedGeneration»), .«category», (.str "qualified")),
  ((.prov .«qualifiedGeneration»), .«component», (.str "entities-activities")),
  ((.prov .«qualifiedGeneration»), .«inverse», (.str "qualifiedGenerationOf")),
  ((.prov .«qualifiedGeneration»), .«sharesDefinitionWith», (.name (.prov .«Generation»))),
  ((.prov .«qualifiedGeneration»), .«unqualifiedForm», (.name (.prov .«wasGeneratedBy»))),
  ((.prov .«qualifiedInfluence»), .«category», (.str "qualified")),
  ((.prov .«qualifiedInfluence»), .«component», (.str "derivations")),
  ((.prov .«qualifiedInfluence»), .«inverse», (.str "qualifiedInfluenceOf")),
  ((.prov .«qualifiedInfluence»), .«sharesDefinitionWith», (.name (.prov .«Influence»))),
  ((.prov .«qualifiedInfluence»), .«unqualifiedForm», (.name (.prov .«wasInfluencedBy»))),
  ((.prov .«qualifiedInvalidation»), .«category», (.str "qualified")),
  ((.prov .«qualifiedInvalidation»), .«component», (.str "entities-activities")),
  ((.prov .«qualifiedInvalidation»), .«inverse», (.str "qualifiedInvalidationOf")),
  ((.prov .«qualifiedInvalidation»), .«sharesDefinitionWith», (.name (.prov .«Invalidation»))),
  ((.prov .«qualifiedInvalidation»), .«unqualifiedForm», (.name (.prov .«wasInvalidatedBy»))),
  ((.prov .«qualifiedPrimarySource»), .«category», (.str "qualified")),
  ((.prov .«qualifiedPrimarySource»), .«component», (.str "derivations")),
  ((.prov .«qualifiedPrimarySource»), .«inverse», (.str "qualifiedSourceOf")),
  ((.prov .«qualifiedPrimarySource»), .«sharesDefinitionWith», (.name (.prov .«PrimarySource»))),
  ((.prov .«qualifiedPrimarySource»), .«unqualifiedForm», (.name (.prov .«hadPrimarySource»))),
  ((.prov .«qualifiedQuotation»), .«category», (.str "qualified")),
  ((.prov .«qualifiedQuotation»), .«component», (.str "derivations")),
  ((.prov .«qualifiedQuotation»), .«inverse», (.str "qualifiedQuotationOf")),
  ((.prov .«qualifiedQuotation»), .«sharesDefinitionWith», (.name (.prov .«Quotation»))),
  ((.prov .«qualifiedQuotation»), .«unqualifiedForm», (.name (.prov .«wasQuotedFrom»))),
  ((.prov .«qualifiedRevision»), .«category», (.str "qualified")),
  ((.prov .«qualifiedRevision»), .«component», (.str "derivations")),
  ((.prov .«qualifiedRevision»), .«inverse», (.str "revisedEntity")),
  ((.prov .«qualifiedRevision»), .«sharesDefinitionWith», (.name (.prov .«Revision»))),
  ((.prov .«qualifiedRevision»), .«unqualifiedForm», (.name (.prov .«wasRevisionOf»))),
  ((.prov .«qualifiedStart»), .«category», (.str "qualified")),
  ((.prov .«qualifiedStart»), .«component», (.str "entities-activities")),
  ((.prov .«qualifiedStart»), .«inverse», (.str "qualifiedStartOf")),
  ((.prov .«qualifiedStart»), .«sharesDefinitionWith», (.name (.prov .«Start»))),
  ((.prov .«qualifiedStart»), .«unqualifiedForm», (.name (.prov .«wasStartedBy»))),
  ((.prov .«qualifiedUsage»), .«category», (.str "qualified")),
  ((.prov .«qualifiedUsage»), .«component», (.str "entities-activities")),
  ((.prov .«qualifiedUsage»), .«inverse», (.str "qualifiedUsingActivity")),
  ((.prov .«qualifiedUsage»), .«sharesDefinitionWith», (.name (.prov .«Usage»))),
  ((.prov .«qualifiedUsage»), .«unqualifiedForm», (.name (.prov .«used»))),
  ((.prov .«specializationOf»), .«category», (.str "expanded")),
  ((.prov .«specializationOf»), .«component», (.str "alternate")),
  ((.prov .«specializationOf»), .«constraints», (.str "http://www.w3.org/TR/2013/REC-prov-constraints-20130430/#prov-dm-constraints-fig")),
  ((.prov .«specializationOf»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-specialization")),
  ((.prov .«specializationOf»), .«inverse», (.str "generalizationOf")),
  ((.prov .«specializationOf»), .«n», (.str "http://www.w3.org/TR/2013/REC-prov-n-20130430/#expression-specialization")),
  ((.prov .«startedAtTime»), .«category», (.str "starting-point")),
  ((.prov .«startedAtTime»), .«component», (.str "entities-activities")),
  ((.prov .«startedAtTime»), .«qualifiedForm», (.name (.prov .«Start»))),
  ((.prov .«startedAtTime»), .«qualifiedForm», (.name (.prov .«atTime»))),
  ((.prov .«used»), .«category», (.str "starting-point")),
  ((.prov .«used»), .«component», (.str "entities-activities")),
  ((.prov .«used»), .«inverse», (.str "wasUsedBy")),
  ((.prov .«used»), .«qualifiedForm», (.name (.prov .«Usage»))),
  ((.prov .«used»), .«qualifiedForm», (.name (.prov .«qualifiedUsage»))),
  ((.prov .«value»), .«category», (.str "expanded")),
  ((.prov .«value»), .«component», (.str "entities-activities")),
  ((.prov .«value»), .«dm», (.str "http://www.w3.org/TR/2013/REC-prov-dm-20130430/#term-attribute-value")),
  ((.prov .«wasAssociatedWith»), .«category», (.str "starting-point")),
  ((.prov .«wasAssociatedWith»), .«component», (.str "agents-responsibility")),
  ((.prov .«wasAssociatedWith»), .«inverse», (.str "wasAssociateFor")),
  ((.prov .«wasAssociatedWith»), .«qualifiedForm», (.name (.prov .«Association»))),
  ((.prov .«wasAssociatedWith»), .«qualifiedForm», (.name (.prov .«qualifiedAssociation»))),
  ((.prov .«wasAttributedTo»), .«category», (.str "starting-point")),
  ((.prov .«wasAttributedTo»), .«component», (.str "agents-responsibility")),
  ((.prov .«wasAttributedTo»), .«inverse», (.str "contributed")),
  ((.prov .«wasAttributedTo»), .«qualifiedForm», (.name (.prov .«Attribution»))),
  ((.prov .«wasAttributedTo»), .«qualifiedForm», (.name (.prov .«qualifiedAttribution»))),
  ((.prov .«wasDerivedFrom»), .«category», (.str "starting-point")),
  ((.prov .«wasDerivedFrom»), .«component», (.str "derivations")),
  ((.prov .«wasDerivedFrom»), .«inverse», (.str "hadDerivation")),
  ((.prov .«wasDerivedFrom»), .«qualifiedForm», (.name (.prov .«Derivation»))),
  ((.prov .«wasDerivedFrom»), .«qualifiedForm», (.name (.prov .«qualifiedDerivation»))),
  ((.prov .«wasEndedBy»), .«category», (.str "expanded")),
  ((.prov .«wasEndedBy»), .«component», (.str "entities-activities")),
  ((.prov .«wasEndedBy»), .«inverse», (.str "ended")),
  ((.prov .«wasEndedBy»), .«qualifiedForm», (.name (.prov .«End»))),
  ((.prov .«wasEndedBy»), .«qualifiedForm», (.name (.prov .«qualifiedEnd»))),
  ((.prov .«wasGeneratedBy»), .«category», (.str "starting-point")),
  ((.prov .«wasGeneratedBy»), .«component», (.str "entities-activities")),
  ((.prov .«wasGeneratedBy»), .«inverse», (.str "generated")),
  ((.prov .«wasGeneratedBy»), .«qualifiedForm», (.name (.prov .«Generation»))),
  ((.prov .«wasGeneratedBy»), .«qualifiedForm», (.name (.prov .«qualifiedGeneration»))),
  ((.prov .«wasInfluencedBy»), .«category», (.str "qualified")),
  ((.prov .«wasInfluencedBy»), .«component», (.str "agents-responsibility")),
  ((.prov .«wasInfluencedBy»), .«inverse», (.str "influenced")),
  ((.prov .«wasInfluencedBy»), .«qualifiedForm», (.name (.prov .«Influence»))),
  ((.prov .«wasInfluencedBy»), .«qualifiedForm», (.name (.prov .«qualifiedInfluence»))),
  ((.prov .«wasInfluencedBy»), .«sharesDefinitionWith», (.name (.prov .«Influence»))),
  ((.prov .«wasInformedBy»), .«category», (.str "starting-point")),
  ((.prov .«wasInformedBy»), .«component», (.str "entities-activities")),
  ((.prov .«wasInformedBy»), .«inverse», (.str "informed")),
  ((.prov .«wasInformedBy»), .«qualifiedForm», (.name (.prov .«Communication»))),
  ((.prov .«wasInformedBy»), .«qualifiedForm», (.name (.prov .«qualifiedCommunication»))),
  ((.prov .«wasInvalidatedBy»), .«category», (.str "expanded")),
  ((.prov .«wasInvalidatedBy»), .«component», (.str "entities-activities")),
  ((.prov .«wasInvalidatedBy»), .«inverse», (.str "invalidated")),
  ((.prov .«wasInvalidatedBy»), .«qualifiedForm», (.name (.prov .«Invalidation»))),
  ((.prov .«wasInvalidatedBy»), .«qualifiedForm», (.name (.prov .«qualifiedInvalidation»))),
  ((.prov .«wasQuotedFrom»), .«category», (.str "expanded")),
  ((.prov .«wasQuotedFrom»), .«component», (.str "derivations")),
  ((.prov .«wasQuotedFrom»), .«inverse», (.str "quotedAs")),
  ((.prov .«wasQuotedFrom»), .«qualifiedForm», (.name (.prov .«Quotation»))),
  ((.prov .«wasQuotedFrom»), .«qualifiedForm», (.name (.prov .«qualifiedQuotation»))),
  ((.prov .«wasRevisionOf»), .«category», (.str "expanded")),
  ((.prov .«wasRevisionOf»), .«component», (.str "derivations")),
  ((.prov .«wasRevisionOf»), .«inverse», (.str "hadRevision")),
  ((.prov .«wasRevisionOf»), .«qualifiedForm», (.name (.prov .«Revision»))),
  ((.prov .«wasRevisionOf»), .«qualifiedForm», (.name (.prov .«qualifiedRevision»))),
  ((.prov .«wasStartedBy»), .«category», (.str "expanded")),
  ((.prov .«wasStartedBy»), .«component», (.str "entities-activities")),
  ((.prov .«wasStartedBy»), .«inverse», (.str "started")),
  ((.prov .«wasStartedBy»), .«qualifiedForm», (.name (.prov .«Start»))),
  ((.prov .«wasStartedBy»), .«qualifiedForm», (.name (.prov .«qualifiedStart»))) ]

/-- Every rdfs:label assertion (81). -/
def labels : List (Name × String) := [
  ((.prov .«Activity»), "Activity"),
  ((.prov .«ActivityInfluence»), "ActivityInfluence"),
  ((.prov .«Agent»), "Agent"),
  ((.prov .«AgentInfluence»), "AgentInfluence"),
  ((.prov .«Association»), "Association"),
  ((.prov .«Attribution»), "Attribution"),
  ((.prov .«Bundle»), "Bundle"),
  ((.prov .«Collection»), "Collection"),
  ((.prov .«Communication»), "Communication"),
  ((.prov .«Delegation»), "Delegation"),
  ((.prov .«Derivation»), "Derivation"),
  ((.prov .«EmptyCollection»), "EmptyCollection"),
  ((.prov .«End»), "End"),
  ((.prov .«Entity»), "Entity"),
  ((.prov .«EntityInfluence»), "EntityInfluence"),
  ((.prov .«Generation»), "Generation"),
  ((.prov .«Influence»), "Influence"),
  ((.prov .«InstantaneousEvent»), "InstantaneousEvent"),
  ((.prov .«Invalidation»), "Invalidation"),
  ((.prov .«Location»), "Location"),
  ((.prov .«Organization»), "Organization"),
  ((.prov .«Person»), "Person"),
  ((.prov .«Plan»), "Plan"),
  ((.prov .«PrimarySource»), "PrimarySource"),
  ((.prov .«Quotation»), "Quotation"),
  ((.prov .«Revision»), "Revision"),
  ((.prov .«Role»), "Role"),
  ((.prov .«SoftwareAgent»), "SoftwareAgent"),
  ((.prov .«Start»), "Start"),
  ((.prov .«Usage»), "Usage"),
  ((.prov .«actedOnBehalfOf»), "actedOnBehalfOf"),
  ((.prov .«activity»), "activity"),
  ((.prov .«agent»), "agent"),
  ((.prov .«alternateOf»), "alternateOf"),
  ((.prov .«atLocation»), "atLocation"),
  ((.prov .«atTime»), "atTime"),
  ((.prov .«endedAtTime»), "endedAtTime"),
  ((.prov .«entity»), "entity"),
  ((.prov .«generated»), "generated"),
  ((.prov .«generatedAtTime»), "generatedAtTime"),
  ((.prov .«hadActivity»), "hadActivity"),
  ((.prov .«hadGeneration»), "hadGeneration"),
  ((.prov .«hadMember»), "hadMember"),
  ((.prov .«hadPlan»), "hadPlan"),
  ((.prov .«hadPrimarySource»), "hadPrimarySource"),
  ((.prov .«hadRole»), "hadRole"),
  ((.prov .«hadUsage»), "hadUsage"),
  ((.prov .«influenced»), "influenced"),
  ((.prov .«influencer»), "influencer"),
  ((.prov .«invalidated»), "invalidated"),
  ((.prov .«invalidatedAtTime»), "invalidatedAtTime"),
  ((.prov .«qualifiedAssociation»), "qualifiedAssociation"),
  ((.prov .«qualifiedAttribution»), "qualifiedAttribution"),
  ((.prov .«qualifiedCommunication»), "qualifiedCommunication"),
  ((.prov .«qualifiedDelegation»), "qualifiedDelegation"),
  ((.prov .«qualifiedDerivation»), "qualifiedDerivation"),
  ((.prov .«qualifiedEnd»), "qualifiedEnd"),
  ((.prov .«qualifiedGeneration»), "qualifiedGeneration"),
  ((.prov .«qualifiedInfluence»), "qualifiedInfluence"),
  ((.prov .«qualifiedInvalidation»), "qualifiedInvalidation"),
  ((.prov .«qualifiedPrimarySource»), "qualifiedPrimarySource"),
  ((.prov .«qualifiedQuotation»), "qualifiedQuotation"),
  ((.prov .«qualifiedRevision»), "qualifiedRevision"),
  ((.prov .«qualifiedStart»), "qualifiedStart"),
  ((.prov .«qualifiedUsage»), "qualifiedUsage"),
  ((.prov .«specializationOf»), "specializationOf"),
  ((.prov .«startedAtTime»), "startedAtTime"),
  ((.prov .«used»), "used"),
  ((.prov .«value»), "value"),
  ((.prov .«wasAssociatedWith»), "wasAssociatedWith"),
  ((.prov .«wasAttributedTo»), "wasAttributedTo"),
  ((.prov .«wasDerivedFrom»), "wasDerivedFrom"),
  ((.prov .«wasEndedBy»), "wasEndedBy"),
  ((.prov .«wasGeneratedBy»), "wasGeneratedBy"),
  ((.prov .«wasInfluencedBy»), "wasInfluencedBy"),
  ((.prov .«wasInformedBy»), "wasInformedBy"),
  ((.prov .«wasInvalidatedBy»), "wasInvalidatedBy"),
  ((.prov .«wasQuotedFrom»), "wasQuotedFrom"),
  ((.prov .«wasRevisionOf»), "wasRevisionOf"),
  ((.prov .«wasStartedBy»), "wasStartedBy"),
  ((.ext "http://www.w3.org/ns/prov-o#"), "W3C PROVenance Interchange Ontology (PROV-O)") ]

/-- The eight reified axiom annotations (owl:Axiom with annotatedProperty, annotatedSource, annotatedTarget). -/
def annotatedAxioms : List AnnotatedAxiom := [
  ⟨(.ext "rdfs:range"), (.prov .«hadMember»), (.named (.prov .«Entity»))⟩,
  ⟨(.ext "rdfs:subPropertyOf"), (.prov .«hadPrimarySource»), (.named (.prov .«wasDerivedFrom»))⟩,
  ⟨(.ext "rdfs:subPropertyOf"), (.prov .«wasAttributedTo»), (.named (.prov .«wasInfluencedBy»))⟩,
  ⟨(.ext "rdfs:subPropertyOf"), (.prov .«wasDerivedFrom»), (.named (.prov .«wasInfluencedBy»))⟩,
  ⟨(.ext "rdfs:range"), (.prov .«wasInfluencedBy»), (.union [(.prov .«Activity»), (.prov .«Agent»), (.prov .«Entity»)])⟩,
  ⟨(.ext "rdfs:domain"), (.prov .«wasInfluencedBy»), (.union [(.prov .«Activity»), (.prov .«Agent»), (.prov .«Entity»)])⟩,
  ⟨(.ext "rdfs:subPropertyOf"), (.prov .«wasQuotedFrom»), (.named (.prov .«wasDerivedFrom»))⟩,
  ⟨(.ext "rdfs:subPropertyOf"), (.prov .«wasRevisionOf»), (.named (.prov .«wasDerivedFrom»))⟩ ]

/-- Ontology header triples of <http://www.w3.org/ns/prov-o#>. -/
def header : List (Name × Name × String) := [
  ((.ext "http://www.w3.org/ns/prov-o#"), (.ext "owl:versionIRI"), "http://www.w3.org/ns/prov-o-20130430"),
  ((.ext "http://www.w3.org/ns/prov-o#"), (.ext "owl:versionInfo"), "Recommendation version 2013-04-30"),
  ((.ext "http://www.w3.org/ns/prov-o#"), (.prov .«specializationOf»), "http://www.w3.org/ns/prov-o"),
  ((.ext "http://www.w3.org/ns/prov-o#"), (.prov .«wasRevisionOf»), "http://www.w3.org/ns/prov-o-20130312") ]
/-! GENERATED-END -/

/-! ## Tables of the document (transcribed from the saved HTML text by script) -/

/-- §2 "Starting Point classes and properties" list (12 terms). -/
def section2StartingPoint : List P := [.«Entity», .«Activity», .«Agent», .«wasGeneratedBy», .«wasDerivedFrom», .«wasAttributedTo», .«startedAtTime», .«used», .«wasInformedBy», .«endedAtTime», .«wasAssociatedWith», .«actedOnBehalfOf»]

/-- §2 "Expanded classes and properties" list (23 terms). -/
def section2Expanded : List P := [.«Collection», .«EmptyCollection», .«Bundle», .«Person», .«SoftwareAgent», .«Organization», .«Location», .«alternateOf», .«specializationOf», .«generatedAtTime», .«hadPrimarySource», .«value», .«wasQuotedFrom», .«wasRevisionOf», .«invalidatedAtTime», .«wasInvalidatedBy», .«hadMember», .«wasStartedBy», .«wasEndedBy», .«invalidated», .«influenced», .«atLocation», .«generated»]

/-- §2 "Qualified classes and properties" list (45 terms). -/
def section2Qualified : List P := [.«Influence», .«EntityInfluence», .«Usage», .«Start», .«End», .«Derivation», .«PrimarySource», .«Quotation», .«Revision», .«ActivityInfluence», .«Generation», .«Communication», .«Invalidation», .«AgentInfluence», .«Attribution», .«Association», .«Plan», .«Delegation», .«InstantaneousEvent», .«Role», .«wasInfluencedBy», .«qualifiedInfluence», .«qualifiedGeneration», .«qualifiedDerivation», .«qualifiedPrimarySource», .«qualifiedQuotation», .«qualifiedRevision», .«qualifiedAttribution», .«qualifiedInvalidation», .«qualifiedStart», .«qualifiedUsage», .«qualifiedCommunication», .«qualifiedAssociation», .«qualifiedEnd», .«qualifiedDelegation», .«influencer», .«entity», .«hadUsage», .«hadGeneration», .«activity», .«agent», .«hadPlan», .«hadActivity», .«atTime», .«hadRole»]

/-- Appendix B "Table 5: Names of inverses" (normative section), every row: domain, PROV-O property, recommended inverse name, range ("union" = an owl:unionOf class; the prov:influenced row has empty domain and no range cell). -/
def appendixBInverses : List InverseRow := [
  ⟨some (.cls (.prov .«Agent»)), .«actedOnBehalfOf», "hadDelegate", some (.cls (.prov .«Agent»))⟩,
  ⟨some (.cls (.prov .«ActivityInfluence»)), .«activity», "activityOfInfluence", some (.cls (.prov .«Activity»))⟩,
  ⟨some (.cls (.prov .«AgentInfluence»)), .«agent», "agentOfInfluence", some (.cls (.prov .«Agent»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«alternateOf», "alternateOf", some (.cls (.prov .«Entity»))⟩,
  ⟨some .union, .«atLocation», "locationOf", some (.cls (.prov .«Location»))⟩,
  ⟨some (.cls (.prov .«EntityInfluence»)), .«entity», "entityOfInfluence", some (.cls (.prov .«Entity»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«generated», "wasGeneratedBy", some (.cls (.prov .«Entity»))⟩,
  ⟨some .union, .«hadActivity», "wasActivityOfInfluence", some (.cls (.prov .«Activity»))⟩,
  ⟨some (.cls (.prov .«Derivation»)), .«hadGeneration», "generatedAsDerivation", some (.cls (.prov .«Generation»))⟩,
  ⟨some (.cls (.prov .«Collection»)), .«hadMember», "wasMemberOf", some (.cls (.prov .«Entity»))⟩,
  ⟨some (.cls (.prov .«Association»)), .«hadPlan», "wasPlanOf", some (.cls (.prov .«Plan»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«hadPrimarySource», "wasPrimarySourceOf", some (.cls (.prov .«Entity»))⟩,
  ⟨some .union, .«hadRole», "wasRoleIn", some (.cls (.prov .«Role»))⟩,
  ⟨some (.cls (.prov .«Derivation»)), .«hadUsage», "wasUsedInDerivation", some (.cls (.prov .«Usage»))⟩,
  ⟨none, .«influenced», "wasInfluencedBy", none⟩,
  ⟨some (.cls (.prov .«Influence»)), .«influencer», "hadInfluence", some .union⟩,
  ⟨some (.cls (.prov .«Activity»)), .«invalidated», "wasInvalidatedBy", some (.cls (.prov .«Entity»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«qualifiedAssociation», "qualifiedAssociationOf", some (.cls (.prov .«Association»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«qualifiedAttribution», "qualifiedAttributionOf", some (.cls (.prov .«Attribution»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«qualifiedCommunication», "qualifiedCommunicationOf", some (.cls (.prov .«Communication»))⟩,
  ⟨some (.cls (.prov .«Agent»)), .«qualifiedDelegation», "qualifiedDelegationOf", some (.cls (.prov .«Delegation»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«qualifiedDerivation», "qualifiedDerivationOf", some (.cls (.prov .«Derivation»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«qualifiedEnd», "qualifiedEndOf", some (.cls (.prov .«End»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«qualifiedGeneration», "qualifiedGenerationOf", some (.cls (.prov .«Generation»))⟩,
  ⟨some .union, .«qualifiedInfluence», "qualifiedInfluenceOf", some (.cls (.prov .«Influence»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«qualifiedInvalidation», "qualifiedInvalidationOf", some (.cls (.prov .«Invalidation»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«qualifiedPrimarySource», "qualifiedSourceOf", some (.cls (.prov .«PrimarySource»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«qualifiedQuotation», "qualifiedQuotationOf", some (.cls (.prov .«Quotation»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«qualifiedRevision», "revisedEntity", some (.cls (.prov .«Revision»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«qualifiedStart», "qualifiedStartOf", some (.cls (.prov .«Start»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«qualifiedUsage», "qualifiedUsingActivity", some (.cls (.prov .«Usage»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«specializationOf», "generalizationOf", some (.cls (.prov .«Entity»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«used», "wasUsedBy", some (.cls (.prov .«Entity»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«wasAssociatedWith», "wasAssociateFor", some (.cls (.prov .«Agent»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«wasAttributedTo», "contributed", some (.cls (.prov .«Agent»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«wasDerivedFrom», "hadDerivation", some (.cls (.prov .«Entity»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«wasEndedBy», "ended", some (.cls (.prov .«Entity»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«wasGeneratedBy», "generated", some (.cls (.prov .«Activity»))⟩,
  ⟨some .union, .«wasInfluencedBy», "influenced", some .union⟩,
  ⟨some (.cls (.prov .«Activity»)), .«wasInformedBy», "informed", some (.cls (.prov .«Activity»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«wasInvalidatedBy», "invalidated", some (.cls (.prov .«Activity»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«wasQuotedFrom», "quotedAs", some (.cls (.prov .«Entity»))⟩,
  ⟨some (.cls (.prov .«Entity»)), .«wasRevisionOf», "hadRevision", some (.cls (.prov .«Entity»))⟩,
  ⟨some (.cls (.prov .«Activity»)), .«wasStartedBy», "started", some (.cls (.prov .«Entity»))⟩ ]

set_option maxRecDepth 100000

/-! ## Accessors -/

/-- `owl:Thing`. -/
def owlThing : Name := .ext "owl:Thing"


/-- `prov:X` as a name. -/
@[reducible] def pn (p : P) : Name := .prov p

/-- Declared with the given kind (an `rdf:type` triple). -/
def declaredAs (n : Name) (k : DeclKind) : Bool := declarations.contains (n, k)

/-- Values of annotation property `a` on subject `n`. -/
def annValues (n : Name) (a : P) : List AnnValue :=
  (annotations.filter (fun x => x.1 == n && x.2.1 == a)).map (·.2.2)

/-- The `prov:category` annotation of a term. -/
def category (p : P) : List AnnValue := annValues (pn p) .«category»

/-- Look up a PROV term by local name. -/
def P.ofName? (s : String) : Option P := P.all.find? (fun p => p.localName == s)

/-- The PROV terms declared as classes / object properties / datatype properties. -/
def classes : List P := P.all.filter (fun p => declaredAs (pn p) .cls)
def objectProperties : List P := P.all.filter (fun p => declaredAs (pn p) .objectProperty)
def datatypeProperties : List P := P.all.filter (fun p => declaredAs (pn p) .datatypeProperty)
def annotationProperties : List P := P.all.filter (fun p => declaredAs (pn p) .annotationProperty)

/-- Sizes of the vocabulary: 30 classes, 44 object properties, 6 datatype properties, 17
annotation properties in the PROV namespace (counted over PROV names; `owl:Thing` is also
declared a class in the file), 189 logical axioms. -/
theorem vocabulary_sizes :
    classes.length = 30 ∧ objectProperties.length = 44 ∧ datatypeProperties.length = 6 ∧
    axioms.length = 189 := by decide

/-! ## §2 "PROV-O at a glance": the three category lists agree with `prov:category` -/

/-- Every term listed in §2 under a category carries that `prov:category` annotation, and every
term annotated with a category is listed under it, except prov:Plan (see `plan_two_categories`). -/
theorem section2_lists_agree_with_file :
    section2StartingPoint.all (fun p => (category p).contains (.str "starting-point")) = true ∧
    section2Expanded.all (fun p => (category p).contains (.str "expanded")) = true ∧
    section2Qualified.all (fun p => (category p).contains (.str "qualified")) = true ∧
    P.all.all (fun p =>
      (!(category p).contains (.str "starting-point") || section2StartingPoint.contains p) &&
      (!(category p).contains (.str "expanded") || section2Expanded.contains p || p == .«Plan») &&
      (!(category p).contains (.str "qualified") || section2Qualified.contains p)) = true := by
  decide

/-- prov:Plan is the only term with two `prov:category` values ("expanded" and "qualified");
§2 lists it only among the qualified terms. -/
theorem plan_two_categories :
    (P.all.filter (fun p => (category p).length > 1)) = [.«Plan»] ∧
    category .«Plan» = [.str "expanded", .str "qualified"] ∧
    section2Expanded.contains .«Plan» = false := by decide

/-! ## §3.3 Tables 2 and 3: the qualification pattern -/

/-- Row of Tables 2/3: "Influenced Class | Unqualified Influence | Influencing Class |
Qualification Property | Qualified Influence | Influencer Property". -/
structure QualRow where
  influenced : CE
  unqualified : P
  influencing : CE
  qualProp : P
  qualClass : P
  influencerProp : P
deriving DecidableEq, Repr, Inhabited

def eaa : CE := .union [pn .«Activity», pn .«Agent», pn .«Entity»]

/-- Table 2 "Qualification Property and Qualified Influence Class used to qualify a
Starting-point Property" (normative), all seven rows. -/
def table2 : List QualRow :=
  [ ⟨.named (pn .«Entity»), .«wasGeneratedBy», .named (pn .«Activity»), .«qualifiedGeneration», .«Generation», .«activity»⟩,
    ⟨.named (pn .«Entity»), .«wasDerivedFrom», .named (pn .«Entity»), .«qualifiedDerivation», .«Derivation», .«entity»⟩,
    ⟨.named (pn .«Entity»), .«wasAttributedTo», .named (pn .«Agent»), .«qualifiedAttribution», .«Attribution», .«agent»⟩,
    ⟨.named (pn .«Activity»), .«used», .named (pn .«Entity»), .«qualifiedUsage», .«Usage», .«entity»⟩,
    ⟨.named (pn .«Activity»), .«wasInformedBy», .named (pn .«Activity»), .«qualifiedCommunication», .«Communication», .«activity»⟩,
    ⟨.named (pn .«Activity»), .«wasAssociatedWith», .named (pn .«Agent»), .«qualifiedAssociation», .«Association», .«agent»⟩,
    ⟨.named (pn .«Agent»), .«actedOnBehalfOf», .named (pn .«Agent»), .«qualifiedDelegation», .«Delegation», .«agent»⟩ ]

/-- Table 3 "Qualification Property and Qualified Influence Class used to qualify an Expanded
Property" (normative), all seven rows. -/
def table3 : List QualRow :=
  [ ⟨eaa, .«wasInfluencedBy», eaa, .«qualifiedInfluence», .«Influence», .«influencer»⟩,
    ⟨.named (pn .«Entity»), .«hadPrimarySource», .named (pn .«Entity»), .«qualifiedPrimarySource», .«PrimarySource», .«entity»⟩,
    ⟨.named (pn .«Entity»), .«wasQuotedFrom», .named (pn .«Entity»), .«qualifiedQuotation», .«Quotation», .«entity»⟩,
    ⟨.named (pn .«Entity»), .«wasRevisionOf», .named (pn .«Entity»), .«qualifiedRevision», .«Revision», .«entity»⟩,
    ⟨.named (pn .«Entity»), .«wasInvalidatedBy», .named (pn .«Activity»), .«qualifiedInvalidation», .«Invalidation», .«activity»⟩,
    ⟨.named (pn .«Activity»), .«wasStartedBy», .named (pn .«Entity»), .«qualifiedStart», .«Start», .«entity»⟩,
    ⟨.named (pn .«Activity»), .«wasEndedBy», .named (pn .«Entity»), .«qualifiedEnd», .«End», .«entity»⟩ ]

/-- The parts of a row that the OWL file states: annotations `prov:qualifiedForm` (property and
class), `prov:unqualifiedForm`, domain and range of the unqualified property, domain and range
of the qualification property, and the property chain
`qualificationProperty o influencerProperty ⊑ unqualifiedProperty`. -/
def rowChecks (r : QualRow) : List Bool :=
  [ (annValues (pn r.unqualified) .«qualifiedForm»).contains (.name (pn r.qualProp)),
    (annValues (pn r.unqualified) .«qualifiedForm»).contains (.name (pn r.qualClass)),
    annValues (pn r.qualClass) .«unqualifiedForm» == [.name (pn r.unqualified)],
    axioms.contains (.domain (pn r.unqualified) r.influenced),
    axioms.contains (.range (pn r.unqualified) r.influencing),
    axioms.contains (.domain (pn r.qualProp) r.influenced),
    axioms.contains (.range (pn r.qualProp) (.named (pn r.qualClass))),
    axioms.contains (.propertyChain (pn r.unqualified) [pn r.qualProp, pn r.influencerProp]) ]

/-- All thirteen rows other than wasInfluencedBy agree with the file on every point. -/
theorem tables23_agree_with_file :
    (table2 ++ table3.drop 1).all (fun r => (rowChecks r).all id) = true := by decide

/-- The wasInfluencedBy row of Table 3 agrees on annotations, domain and range, but the file has
no property chain `qualifiedInfluence o influencer ⊑ wasInfluencedBy` (the only row of Tables
2-3 whose pattern is not axiomatised), and the qualification property has the union as domain. -/
theorem table3_influence_row :
    rowChecks (table3.head!) = [true, true, true, true, true, true, true, false] := by decide

/-- §3.3 "All influence classes (e.g. prov:Association, prov:Usage) are extensions of
prov:Influence and either prov:EntityInfluence, prov:ActivityInfluence, or
prov:AgentInfluence, which determine the property used to cite the influencing resource":
checked on the qualified classes of Tables 2-3 (the direct superclass, then Influence). -/
def superClasses (c : P) : List Name :=
  axioms.filterMap (fun a => match a with
    | .subClassOf (.prov c') (.named d) => if c' == c then some d else none
    | _ => none)

def influenceKindOf (prop : P) : P :=
  match prop with
  | .«entity» => .«EntityInfluence»
  | .«activity» => .«ActivityInfluence»
  | .«agent» => .«AgentInfluence»
  | _ => .«Influence»

theorem qualified_classes_extend_kind :
    (table2 ++ table3.drop 1).all (fun r =>
      let k := influenceKindOf r.influencerProp
      ((superClasses r.qualClass).contains (pn k) ||
        (superClasses r.qualClass).any (fun d => match d with
          | .prov d' => (superClasses d').contains (pn k)
          | _ => false)) &&
      (superClasses k).contains (pn .«Influence»)) = true := by decide

/-! ## Appendix A (informative): OWL 2 RL profile -/

/-- The axioms whose domain or range is an `owl:unionOf` class. -/
def unionAxioms : List Axiom :=
  axioms.filter (fun a => match a with
    | .domain _ (.union _) | .range _ (.union _) => true
    | _ => false)

/-- Appendix A Table 5 "All OWL Axioms in PROV-O that do not conform to the OWL-RL profile". -/
def appendixATable5 : List Axiom :=
  [ .domain (pn .«atLocation») (.union [pn .«Activity», pn .«Agent», pn .«Entity», pn .«InstantaneousEvent»]),
    .domain (pn .«wasInfluencedBy») eaa,
    .range (pn .«wasInfluencedBy») eaa,
    .domain (pn .«hadActivity») (.union [pn .«Delegation», pn .«Derivation», pn .«Start», pn .«End»]),
    .domain (pn .«hadRole») (.union [pn .«Association», pn .«InstantaneousEvent»]) ]

/-- Class expressions equal up to the order of union members. -/
def ceEqUnion : CE → CE → Bool
  | .union xs, .union ys => xs.all ys.contains && ys.all xs.contains && xs.length == ys.length
  | c, d => c == d

/-- Axioms equal up to the order of union members (Table 5 lists `Start` before `End` in the
hadActivity union; the file has `End` before `Start`). -/
def axEqUnion : Axiom → Axiom → Bool
  | .domain p c, .domain q d => p == q && ceEqUnion c d
  | .range p c, .range q d => p == q && ceEqUnion c d
  | a, b => a == b

/-- §1 "With the exception of five axioms, PROV-O conforms to the OWL-RL profile" and Table 5:
the file has six union domain/range axioms: Table 5's five and
`prov:qualifiedInfluence rdfs:domain [owl:unionOf (Activity Agent Entity)]` (the earlier audit's
VOC-2, first half, reproduced on the transcribed file). -/
theorem union_axioms_six :
    unionAxioms.length = 6 ∧ appendixATable5.all (fun a => unionAxioms.any (axEqUnion a)) = true ∧
    unionAxioms.filter (fun a => !appendixATable5.any (axEqUnion a)) =
      [.domain (pn .«qualifiedInfluence») eaa] := by decide

/-- Appendix A Table 6 "Intersecting OWL2 RL compatible domains/ranges": hadActivity and hadRole
also have domain prov:Influence. -/
theorem appendixA_table6 :
    axioms.contains (.domain (pn .«hadActivity») (.named (pn .«Influence»))) = true ∧
    axioms.contains (.domain (pn .«hadRole») (.named (pn .«Influence»))) = true := by decide

/-- The names declared both as annotation property and as object property (illegal punning in
OWL 2 DL): prov:specializationOf and prov:wasRevisionOf (the earlier audit's VOC-2, second
half, reproduced on the Turtle file). -/
theorem punned_properties :
    P.all.filter (fun p => declaredAs (pn p) .annotationProperty && declaredAs (pn p) .objectProperty)
      = [.«specializationOf», .«wasRevisionOf»] := by decide

/-! ## Appendix B (normative): names of inverse properties -/

/-- Every row of Appendix B Table 5 gives the same inverse name as the `prov:inverse` annotation
of the property in the file. -/
theorem appendixB_inverse_names_agree :
    appendixBInverses.all (fun r => annValues (pn r.property) .«inverse» == [.str r.inverseName])
      = true := by decide

/-- Table 5 of Appendix B lists exactly the properties carrying a `prov:inverse` annotation. -/
theorem appendixB_covers_annotated :
    appendixBInverses.length = 44 ∧
    P.all.all (fun p => (annValues (pn p) .«inverse»).isEmpty ||
      appendixBInverses.any (·.property == p)) = true := by decide

/-- Appendix B's domain/range columns against the file, where they name a class. -/
def rowDomainOk (r : InverseRow) : Bool :=
  match r.domain with
  | some (.cls n) => axioms.contains (.domain (pn r.property) (.named n))
  | some .union => axioms.any (fun a => match a with
      | .domain p (.union _) => p == pn r.property
      | _ => false)
  | none => true

def rowRangeOk (r : InverseRow) : Bool :=
  match r.range with
  | some (.cls n) => axioms.contains (.range (pn r.property) (.named n))
  | some .union => axioms.any (fun a => match a with
      | .range p (.union _) => p == pn r.property
      | _ => false)
  | none => true

/-- The only row whose domain or range column disagrees with the file: prov:influencer, range
"union" in Appendix B, `owl:Thing` in the file. -/
theorem appendixB_domain_range_mismatches :
    (appendixBInverses.filter (fun r => !(rowDomainOk r && rowRangeOk r))).map (·.property) =
      [.«influencer»] ∧
    axioms.contains (.range (pn .«influencer») (.named owlThing)) = true := by decide

/-- Appendix B "it only defines two (prov:generated and prov:invalidated)" inverses: the file has
three owl:inverseOf axioms (prov:influenced as well). -/
theorem inverseOf_axioms :
    axioms.filter (fun a => match a with | .inverseOf _ _ => true | _ => false) =
      [.inverseOf (pn .«generated») (pn .«wasGeneratedBy»),
       .inverseOf (pn .«influenced») (pn .«wasInfluencedBy»),
       .inverseOf (pn .«invalidated») (pn .«wasInvalidatedBy»)] := by decide

/-! ## Errata (non-normative) against the file -/

/-- Erratum o-4 ("prov:hadMember is incorrectly asserted to be a subproperty of
prov:wasInfluencedBy"): the published file still has the axiom.  Erratum o-5 (generatedAtTime,
invalidatedAtTime "should not be defined"): both are still declared. -/
theorem errata_not_applied :
    axioms.contains (.subPropertyOf (pn .«hadMember») (pn .«wasInfluencedBy»)) = true ∧
    declaredAs (pn .«generatedAtTime») .datatypeProperty = true ∧
    declaredAs (pn .«invalidatedAtTime») .datatypeProperty = true := by decide

/-! ## Integrity of the file -/

/-- Names in a class expression. -/
def CE.names : CE → List Name
  | .named n => [n]
  | .union ns => ns
  | .maxCard _ p => [p]

/-- PROV names occurring in axioms. -/
def Axiom.names : Axiom → List Name
  | .subClassOf c d => c :: d.names
  | .disjointWith c d => [c, d]
  | .subPropertyOf p q => [p, q]
  | .domain p c => p :: c.names
  | .range p c => p :: c.names
  | .inverseOf p q => [p, q]
  | .propertyChain p ch => p :: ch

/-- Every PROV name used in a logical axiom is declared (as class or property). -/
theorem axiom_names_declared :
    axioms.all (fun a => a.names.all (fun n => match n with
      | .prov _ => declaredAs n .cls || declaredAs n .objectProperty || declaredAs n .datatypeProperty
          || declaredAs n .annotationProperty
      | .ext _ => true)) = true := by decide

/-- The four disjointness axioms of the file. -/
theorem disjointness_axioms :
    axioms.filter (fun a => match a with | .disjointWith _ _ => true | _ => false) =
      [.disjointWith (pn .«Activity») (pn .«Entity»),
       .disjointWith (pn .«ActivityInfluence») (pn .«EntityInfluence»),
       .disjointWith (pn .«Agent») (pn .«InstantaneousEvent»),
       .disjointWith (pn .«Entity») (pn .«InstantaneousEvent»)] := by decide

/-- The `prov:component` annotation of prov:hadMember is "expanded", which is a category name,
not one of the component names used elsewhere ("collections" would be expected). -/
theorem hadMember_component :
    annValues (pn .«hadMember») .«component» = [.str "expanded"] := by decide

/-! ## PROV-DM Appendix A Table 10 against the ontology -/

/-- Every PROV-O name in PROV-DM Table 10 is a class or property of the file. -/
theorem dm_table10_names_declared :
    Dm.table10.all (fun r => r.provO.all (fun s => match P.ofName? s with
      | some p => declaredAs (pn p) .cls || declaredAs (pn p) .objectProperty
      | none => false)) = true := by decide

/-! ## Direct semantics of the axiom kinds (OWL 2 Direct Semantics, restricted) -/

/-- The datatypes of the file (the only one used is `xsd:dateTime`, in the ranges of the time
properties). -/
def datatypeNames : List Name := [.ext "xsd:dateTime"]

/-- An interpretation: a domain, class extensions, property extensions, and the interpretation
`dt` of the datatypes, i.e. their value spaces under the OWL 2 datatype map (the datatype map
and the XML Schema value spaces are another specification: `dt` is an argument).  `owl:Thing` is
interpreted as the whole domain. -/
structure Interp (D : Type) where
  cls : Name → D → Prop
  prop : Name → D → D → Prop
  dt : Name → D → Prop

/-- A name read as a class or, if it is a datatype of the file, through the datatype map. -/
def Interp.ext {D} (I : Interp D) (n : Name) (x : D) : Prop :=
  n = owlThing ∨ (if datatypeNames.contains n then I.dt n x else I.cls n x)

/-- Extension of a class expression. -/
def CE.sem {D} (I : Interp D) : CE → D → Prop
  | .named n, x => I.ext n x
  | .union ns, x => ∃ n ∈ ns, I.ext n x
  | .maxCard k p, x => ∀ ys : List D, ys.Nodup → (∀ y ∈ ys, I.prop p x y) → ys.length ≤ k

/-- Chain relation `p1 o ... o pn`. -/
def chainRel {D} (I : Interp D) : List Name → D → D → Prop
  | [], x, y => x = y
  | p :: ps, x, y => ∃ z, I.prop p x z ∧ chainRel I ps z y

/-- Satisfaction of an axiom (OWL 2 Direct Semantics, Section 2.3 of that document, for the
constructs used here). -/
def Axiom.Sat {D} (I : Interp D) : Axiom → Prop
  | .subClassOf c d => ∀ x, (c = owlThing ∨ I.cls c x) → d.sem I x
  | .disjointWith c d => ∀ x, ¬ (I.cls c x ∧ I.cls d x)
  | .subPropertyOf p q => ∀ x y, I.prop p x y → I.prop q x y
  | .domain p c => ∀ x y, I.prop p x y → c.sem I x
  | .range p c => ∀ x y, I.prop p x y → c.sem I y
  | .inverseOf p q => ∀ x y, I.prop p x y ↔ I.prop q y x
  | .propertyChain p ch => ∀ x y, chainRel I ch x y → I.prop p x y

/-- A model of PROV-O. -/
def Model {D} (I : Interp D) : Prop := ∀ a ∈ axioms, a.Sat I

/-! ## RDF graphs, saturation, model check -/

/-- A triple; individuals and literals are `Name.ext` strings. -/
abbrev Triple := Name × Name × Name

def rdfType : Name := .ext "rdf:type"

/-- The interpretation read off a graph: `x ∈ C` iff `(x rdf:type C) ∈ G`, `(x,y) ∈ p` iff
`(x p y) ∈ G`. -/
def graphInterp (G : List Triple) : Interp Name :=
  ⟨fun c x => (x, rdfType, c) ∈ G, fun p x y => (x, p, y) ∈ G, fun c x => (x, rdfType, c) ∈ G⟩

/-- One forward-chaining round for the axioms that have a deterministic consequence
(subClassOf named, subPropertyOf, named domain/range, inverseOf, two-step chains). -/
def satStep (G : List Triple) : List Triple :=
  let new := axioms.flatMap (fun a => match a with
    | .subClassOf c (.named d) => G.filterMap (fun (x, p, y) =>
        if p == rdfType && y == c && d != owlThing then some (x, rdfType, d) else none)
    | .subPropertyOf p q => G.filterMap (fun (x, p', y) => if p' == p then some (x, q, y) else none)
    | .domain p (.named c) => if c == owlThing then [] else
        G.filterMap (fun (x, p', _) => if p' == p then some (x, rdfType, c) else none)
    | .range p (.named c) => if c == owlThing then [] else
        G.filterMap (fun (_, p', y) => if p' == p then some (y, rdfType, c) else none)
    | .inverseOf p q => G.filterMap (fun (x, p', y) =>
        if p' == p then some (y, q, x) else if p' == q then some (y, p, x) else none)
    | .propertyChain p [q, r] => G.flatMap (fun (x, q', z) => if q' != q then [] else
        G.filterMap (fun (z', r', y) => if z' == z && r' == r then some (x, p, y) else none))
    | _ => [])
  new.foldl (fun H t => if H.contains t then H else H ++ [t]) G

def saturate : Nat → List Triple → List Triple
  | 0, G => G
  | n + 1, G => let G' := satStep G; if G'.length == G.length then G else saturate n G'

/-- Executable check of `Model (graphInterp G)`: each axiom is checked on the triples of G that
can violate it (a class member only exists through an `rdf:type` triple). -/
def CE.semB (G : List Triple) (x : Name) : CE → Bool
  | .named n => n == owlThing || G.contains (x, rdfType, n)
  | .union ns => ns.any (fun n => n == owlThing || G.contains (x, rdfType, n))
  | .maxCard k p => (G.filter (fun (s, p', _) => s == x && p' == p)).length ≤ k

def Axiom.satB (G : List Triple) : Axiom → Bool
  | .subClassOf c d => G.all (fun (x, p, y) => !(p == rdfType && y == c) || d.semB G x)
  | .disjointWith c d => G.all (fun (x, p, y) => !(p == rdfType && y == c) || !G.contains (x, rdfType, d))
  | .subPropertyOf p q => G.all (fun (x, p', y) => p' != p || G.contains (x, q, y))
  | .domain p c => G.all (fun (x, p', _) => p' != p || c.semB G x)
  | .range p c => G.all (fun (_, p', y) => p' != p || c.semB G y)
  | .inverseOf p q => G.all (fun (x, p', y) => (p' != p || G.contains (y, q, x)) && (p' != q || G.contains (y, p, x)))
  | .propertyChain p ch => match ch with
    | [q, r] => G.all (fun (x, q', z) => q' != q || G.all (fun (z', r', y) => z' != z || r' != r || G.contains (x, p, y)))
    | _ => false

def modelB (G : List Triple) : Bool := axioms.all (Axiom.satB G)

/-- Every property chain of the file has length two (so `satStep`/`satB` cover all chains). -/
theorem chains_length_two :
    axioms.all (fun a => match a with | .propertyChain _ ch => ch.length == 2 | _ => true) = true := by
  decide

/-- §3.3 Example 7: ":e1 a prov:Entity; prov:wasGeneratedBy :a1; prov:qualifiedGeneration
:e1Gen.  :e1Gen a prov:Generation; prov:activity :a1; ex:foo :bar.  :a1 a prov:Activity."
Without the unqualified triple, saturation derives `:e1 prov:wasGeneratedBy :a1` from the
property chain, and the saturated graph satisfies every axiom of the file. -/
def example7 : List Triple :=
  [ (.ext ":e1", rdfType, pn .«Entity»), (.ext ":e1", pn .«qualifiedGeneration», .ext ":e1Gen"),
    (.ext ":e1Gen", rdfType, pn .«Generation»), (.ext ":e1Gen", pn .«activity», .ext ":a1"),
    (.ext ":e1Gen", .ext "ex:foo", .ext ":bar"), (.ext ":a1", rdfType, pn .«Activity») ]

theorem example7_chain_and_model :
    (saturate 5 example7).contains (.ext ":e1", pn .«wasGeneratedBy», .ext ":a1") = true ∧
    (saturate 5 example7).contains (.ext ":e1", pn .«wasInfluencedBy», .ext ":a1") = true ∧
    modelB (saturate 5 example7) = true := by decide

/-- A resource typed both Activity and Entity violates the disjointness axiom. -/
theorem activity_entity_clash :
    modelB [(.ext ":x", rdfType, pn .«Activity»), (.ext ":x", rdfType, pn .«Entity»)] = false := by
  decide

end Owl2Verify.SemWeb.Full.Prov.Ontology
