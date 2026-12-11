import Owl2Verify.SemWeb.Full.DataCube.Sparql

/-!
  Owl2Verify.SemWeb.Full.DataCube.Vocab

  The vocabulary of the RDF Data Cube Vocabulary (W3C Recommendation 16 January 2014):
  the index of section 1.1, the vocabulary reference of section 12 (every class and property
  with domain, range, super-classes, super-properties, equivalences and the stated meaning),
  the published vocabulary file `http://purl.org/linked-data/cube` transcribed as an RDF graph,
  their comparison term by term, and the RDFS rules that give the vocabulary its meaning.

  The two big data tables (`docTerms`, `cubeTtl`) were generated from the saved texts of the
  document and of the Turtle file by a script, to avoid transcription errors.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

def foaf (l : String) : Term := .iri ("http://xmlns.com/foaf/0.1/" ++ l)
def dct (l : String) : Term := .iri ("http://purl.org/dc/terms/" ++ l)

/-- A class or a property of the vocabulary. -/
inductive TermKind where
  | cls
  | prop
  deriving DecidableEq, Repr

/-- The range column of a vocabulary-reference entry. -/
inductive Rng where
  | none
  | one (t : Term)
  | unionOf (ts : List Term)
  deriving DecidableEq, Repr

/-- One entry of section 12 (or the same information read from the Turtle file). -/
structure DocTerm where
  name : String
  kind : TermKind
  subClassOf : List Term
  subPropertyOf : List Term
  equivalent : List Term
  domain : List Term
  range : Rng
  comment : String
  deriving DecidableEq, Repr

/-- Section 12 of the document, as generated from the saved text: one entry per class and property. -/
def docTerms : List DocTerm := [
  { name := "DataSet", kind := .cls, subClassOf := [qb "Attachable"], subPropertyOf := [], equivalent := [scovo "Dataset"], domain := [], range := .none, comment := "Represents a collection of observations, possibly organized into various slices, conforming to some common dimensional structure." },
  { name := "Observation", kind := .cls, subClassOf := [qb "Attachable"], subPropertyOf := [], equivalent := [scovo "Item"], domain := [], range := .none, comment := "A single observation in the cube, may have one or more associated measured values." },
  { name := "dataSet", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "Observation"], range := .one (qb "DataSet"), comment := "Indicates the data set of which this observation is a part." },
  { name := "observation", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "ObservationGroup"], range := .one (qb "Observation"), comment := "Indicates a observation contained within this slice of the data set." },
  { name := "ObservationGroup", kind := .cls, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "A, possibly arbitrary, group of observations." },
  { name := "Slice", kind := .cls, subClassOf := [qb "Attachable", qb "ObservationGroup"], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "Denotes a subset of a DataSet defined by fixing a subset of the dimensional values, component properties on the Slice." },
  { name := "slice", kind := .prop, subClassOf := [], subPropertyOf := [qb "observationGroup"], equivalent := [], domain := [qb "DataSet"], range := .one (qb "Slice"), comment := "Indicates a subset of a DataSet defined by fixing a subset of the dimensional values." },
  { name := "observationGroup", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [], range := .one (qb "ObservationGroup"), comment := "Indicates a group of observations. The domain of this property is left open so that a group may be attached to different resources and need not be restricted to a single DataSet." },
  { name := "Attachable", kind := .cls, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "Abstract superclass for everything that can have attributes and dimensions." },
  { name := "ComponentProperty", kind := .cls, subClassOf := [rdf "Property"], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "Abstract super-class of all properties representing dimensions, attributes or measures." },
  { name := "DimensionProperty", kind := .cls, subClassOf := [qb "ComponentProperty", qb "CodedProperty"], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "The class of component properties which represent the dimensions of the cube." },
  { name := "AttributeProperty", kind := .cls, subClassOf := [qb "ComponentProperty"], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "The class of component properties which represent attributes of observations in the cube, e.g. unit of measurement." },
  { name := "MeasureProperty", kind := .cls, subClassOf := [qb "ComponentProperty"], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "The class of component properties which represent the measured value of the phenomenon being observed." },
  { name := "CodedProperty", kind := .cls, subClassOf := [qb "ComponentProperty"], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "Superclass of all coded component properties." },
  { name := "measureType", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [], range := .one (qb "MeasureProperty"), comment := "Generic measure dimension, the value of this dimension indicates which measure (from the set of measures in the DSD) is being given by the observation." },
  { name := "DataStructureDefinition", kind := .cls, subClassOf := [qb "ComponentSet"], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "Defines the structure of a DataSet or slice." },
  { name := "structure", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "DataSet"], range := .one (qb "DataStructureDefinition"), comment := "Indicates the structure to which this data set conforms" },
  { name := "component", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "DataStructureDefinition"], range := .one (qb "ComponentSpecification"), comment := "Indicates a component specification which is included in the structure of the dataset." },
  { name := "ComponentSpecification", kind := .cls, subClassOf := [qb "ComponentSet"], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "Used to define properties of a component (attribute, dimension etc) which are specific to its usage in a DSD." },
  { name := "ComponentSet", kind := .cls, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "Abstract class of things which reference one or more ComponentProperties" },
  { name := "componentProperty", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "ComponentSet"], range := .one (qb "ComponentProperty"), comment := "Indicates a ComponentProperty (i.e. attribute/dimension) expected on a DataSet, or a dimension fixed in a SliceKey." },
  { name := "order", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "ComponentSpecification"], range := .one (xsd "int"), comment := "Indicates a priority order for the components of sets with this structure, used to guide presentations - lower order numbers come before higher numbers, un-numbered components come last." },
  { name := "componentRequired", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "ComponentSpecification"], range := .one (xsd "boolean"), comment := "Indicates whether a component property is required (true) or optional (false) in the context of a DSD. Only applicable to components corresponding to an attribute. Defaults to false (optional)." },
  { name := "componentAttachment", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "ComponentSpecification"], range := .one (rdfs "Class"), comment := "Indicates the level at which the component property should be attached, this might be an qb:DataSet, qb:Slice or qb:Observation, or a qb:MeasureProperty." },
  { name := "dimension", kind := .prop, subClassOf := [], subPropertyOf := [qb "componentProperty"], equivalent := [], domain := [], range := .one (qb "DimensionProperty"), comment := "An alternative to qb:componentProperty which makes explicit that the component is a dimension." },
  { name := "measure", kind := .prop, subClassOf := [], subPropertyOf := [qb "componentProperty"], equivalent := [], domain := [], range := .one (qb "MeasureProperty"), comment := "An alternative to qb:componentProperty which makes explicit that the component is a measure." },
  { name := "attribute", kind := .prop, subClassOf := [], subPropertyOf := [qb "componentProperty"], equivalent := [], domain := [], range := .one (qb "AttributeProperty"), comment := "An alternative to qb:componentProperty which makes explicit that the component is a attribute." },
  { name := "measureDimension", kind := .prop, subClassOf := [], subPropertyOf := [qb "componentProperty"], equivalent := [], domain := [], range := .one (qb "DimensionProperty"), comment := "An alternative to qb:componentProperty which makes explicit that the component is a measure dimension." },
  { name := "SliceKey", kind := .cls, subClassOf := [qb "ComponentSet"], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "Denotes a subset of the component properties of a DataSet which are fixed in the corresponding slices." },
  { name := "sliceStructure", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "Slice"], range := .one (qb "SliceKey"), comment := "Indicates the slice key corresponding to this slice." },
  { name := "sliceKey", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "DataStructureDefinition"], range := .one (qb "SliceKey"), comment := "Indicates a slice key which is used for slices in this dataset." },
  { name := "concept", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "ComponentProperty"], range := .one (skos "Concept"), comment := "Gives the concept which is being measured or indicated by a ComponentProperty." },
  { name := "codeList", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "CodedProperty"], range := .unionOf [skos "ConceptScheme", skos "Collection", qb "HierarchicalCodeList"], comment := "Gives the code list associated with a CodedProperty." },
  { name := "HierarchicalCodeList", kind := .cls, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [], range := .none, comment := "Represents a generalized hierarchy of concepts which can be used for coding. The hierarchy is defined by one or more roots together with a property which relates concepts in the hierarchy to their child concept .  The same concepts may be members of multiple hierarchies provided that different qb:parentChildProperty values are used for each hierarchy." },
  { name := "hierarchyRoot", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "HierarchicalCodeList"], range := .none, comment := "Specifies a root of the hierarchy. A hierarchy may have multiple roots but must have at least one." },
  { name := "parentChildProperty", kind := .prop, subClassOf := [], subPropertyOf := [], equivalent := [], domain := [qb "HierarchicalCodeList"], range := .one (rdf "Property"), comment := "Specifies a property which relates a parent concept in the hierarchy to a child concept. Note that a child may have more than one parent." }]

/-- The published vocabulary file `http://purl.org/linked-data/cube` (Turtle), transcribed triple by triple. -/
def cubeTtl : Graph := [
  (.iri "http://purl.org/linked-data/cube", rdfType, owl "Ontology"),
  (.iri "http://purl.org/linked-data/cube", owl "versionInfo", .lit "0.2" (nsXsd ++ "string") ""),
  (.iri "http://purl.org/linked-data/cube", rdfs "label", .lit "The data cube vocabulary" (nsXsd ++ "string") ""),
  (.iri "http://purl.org/linked-data/cube", rdfs "comment", .lit "This vocabulary allows multi-dimensional data, such as statistics, to be published in RDF. It is based on the core information model from SDMX (and thus also DDI)." (nsXsd ++ "string") ""),
  (.iri "http://purl.org/linked-data/cube", dct "created", .lit "2010-07-12" (nsXsd ++ "date") ""),
  (.iri "http://purl.org/linked-data/cube", dct "modified", .lit "2010-11-27" (nsXsd ++ "date") ""),
  (.iri "http://purl.org/linked-data/cube", dct "modified", .lit "2013-03-02" (nsXsd ++ "date") ""),
  (.iri "http://purl.org/linked-data/cube", dct "modified", .lit "2013-07-26" (nsXsd ++ "date") ""),
  (.iri "http://purl.org/linked-data/cube", dct "title", .lit "Vocabulary for multi-dimensional (e.g. statistical) data publishing" (nsXsd ++ "string") ""),
  (.iri "http://purl.org/linked-data/cube", dct "license", .iri "http://www.opendatacommons.org/licenses/pddl/1.0/"),
  (.bnode "b1", foaf "mbox", .lit "richard@cyganiak.de" (nsXsd ++ "string") ""),
  (.iri "http://purl.org/linked-data/cube", dct "contributor", .bnode "b1"),
  (.bnode "b2", foaf "mbox", .lit "jeni@jenitennison.com" (nsXsd ++ "string") ""),
  (.iri "http://purl.org/linked-data/cube", dct "contributor", .bnode "b2"),
  (.bnode "b3", foaf "mbox", .lit "arofan.gregory@earthlink.net" (nsXsd ++ "string") ""),
  (.iri "http://purl.org/linked-data/cube", dct "contributor", .bnode "b3"),
  (.bnode "b4", foaf "mbox", .lit "ian@epimorphics.com" (nsXsd ++ "string") ""),
  (.iri "http://purl.org/linked-data/cube", dct "contributor", .bnode "b4"),
  (.bnode "b5", foaf "mbox", .lit "dave@epimorphics.com" (nsXsd ++ "string") ""),
  (.iri "http://purl.org/linked-data/cube", dct "contributor", .bnode "b5"),
  (qb "DataSet", rdfType, rdfs "Class"),
  (qb "DataSet", rdfType, owl "Class"),
  (qb "DataSet", rdfs "label", .lit "Data set" (nsRdf ++ "langString") "en"),
  (qb "DataSet", rdfs "comment", .lit "Represents a collection of observations, possibly organized into various slices, conforming to some common dimensional structure." (nsRdf ++ "langString") "en"),
  (qb "DataSet", rdfs "subClassOf", qb "Attachable"),
  (qb "DataSet", owl "equivalentClass", scovo "Dataset"),
  (qb "DataSet", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "Observation", rdfType, rdfs "Class"),
  (qb "Observation", rdfType, owl "Class"),
  (qb "Observation", rdfs "label", .lit "Observation" (nsRdf ++ "langString") "en"),
  (qb "Observation", rdfs "comment", .lit "A single observation in the cube, may have one or more associated measured values" (nsRdf ++ "langString") "en"),
  (qb "Observation", rdfs "subClassOf", qb "Attachable"),
  (qb "Observation", owl "equivalentClass", scovo "Item"),
  (qb "Observation", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "dataSet", rdfType, rdf "Property"),
  (qb "dataSet", rdfType, owl "ObjectProperty"),
  (qb "dataSet", rdfs "label", .lit "data set" (nsRdf ++ "langString") "en"),
  (qb "dataSet", rdfs "comment", .lit "indicates the data set of which this observation is a part" (nsRdf ++ "langString") "en"),
  (qb "dataSet", rdfs "domain", qb "Observation"),
  (qb "dataSet", rdfs "range", qb "DataSet"),
  (qb "dataSet", owl "equivalentProperty", scovo "dataset"),
  (qb "dataSet", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "observation", rdfType, rdf "Property"),
  (qb "observation", rdfType, owl "ObjectProperty"),
  (qb "observation", rdfs "label", .lit "observation" (nsRdf ++ "langString") "en"),
  (qb "observation", rdfs "comment", .lit "indicates a observation contained within this slice of the data set" (nsRdf ++ "langString") "en"),
  (qb "observation", rdfs "domain", qb "ObservationGroup"),
  (qb "observation", rdfs "range", qb "Observation"),
  (qb "observation", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "ObservationGroup", rdfType, rdfs "Class"),
  (qb "ObservationGroup", rdfType, owl "Class"),
  (qb "ObservationGroup", rdfs "label", .lit "Observation Group" (nsRdf ++ "langString") "en"),
  (qb "ObservationGroup", rdfs "comment", .lit "A, possibly arbitrary, group of observations." (nsRdf ++ "langString") "en"),
  (qb "ObservationGroup", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "observationGroup", rdfType, rdf "Property"),
  (qb "observationGroup", rdfType, owl "ObjectProperty"),
  (qb "observationGroup", rdfs "label", .lit "observation group" (nsRdf ++ "langString") "en"),
  (qb "observationGroup", rdfs "comment", .lit "Indicates a group of observations. The domain of this property is left open so that a group may be attached to different resources and need not be restricted to a single DataSet" (nsRdf ++ "langString") "en"),
  (qb "observationGroup", rdfs "range", qb "ObservationGroup"),
  (qb "observationGroup", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "Slice", rdfType, rdfs "Class"),
  (qb "Slice", rdfType, owl "Class"),
  (qb "Slice", rdfs "subClassOf", qb "ObservationGroup"),
  (qb "Slice", rdfs "label", .lit "Slice" (nsRdf ++ "langString") "en"),
  (qb "Slice", rdfs "comment", .lit "Denotes a subset of a DataSet defined by fixing a subset of the dimensional values, component properties on the Slice" (nsRdf ++ "langString") "en"),
  (qb "Slice", rdfs "subClassOf", qb "Attachable"),
  (qb "Slice", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "slice", rdfType, rdf "Property"),
  (qb "slice", rdfType, owl "ObjectProperty"),
  (qb "slice", rdfs "subPropertyOf", qb "observationGroup"),
  (qb "slice", rdfs "label", .lit "slice" (nsRdf ++ "langString") "en"),
  (qb "slice", rdfs "comment", .lit "Indicates a subset of a DataSet defined by fixing a subset of the dimensional values" (nsRdf ++ "langString") "en"),
  (qb "slice", rdfs "domain", qb "DataSet"),
  (qb "slice", rdfs "range", qb "Slice"),
  (qb "slice", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "Attachable", rdfType, rdfs "Class"),
  (qb "Attachable", rdfType, owl "Class"),
  (qb "Attachable", rdfs "label", .lit "Attachable (abstract)" (nsRdf ++ "langString") "en"),
  (qb "Attachable", rdfs "comment", .lit "Abstract superclass for everything that can have attributes and dimensions" (nsRdf ++ "langString") "en"),
  (qb "Attachable", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "ComponentProperty", rdfType, rdfs "Class"),
  (qb "ComponentProperty", rdfType, owl "Class"),
  (qb "ComponentProperty", rdfs "label", .lit "Component property (abstract)" (nsRdf ++ "langString") "en"),
  (qb "ComponentProperty", rdfs "subClassOf", rdf "Property"),
  (qb "ComponentProperty", rdfs "comment", .lit "Abstract super-property of all properties representing dimensions, attributes or measures" (nsRdf ++ "langString") "en"),
  (qb "ComponentProperty", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "DimensionProperty", rdfType, rdfs "Class"),
  (qb "DimensionProperty", rdfType, owl "Class"),
  (qb "DimensionProperty", rdfs "label", .lit "Dimension property" (nsRdf ++ "langString") "en"),
  (qb "DimensionProperty", rdfs "comment", .lit "The class of components which represent the dimensions of the cube" (nsRdf ++ "langString") "en"),
  (qb "DimensionProperty", rdfs "subClassOf", qb "ComponentProperty"),
  (qb "DimensionProperty", rdfs "subClassOf", qb "CodedProperty"),
  (qb "DimensionProperty", owl "disjointWith", qb "MeasureProperty"),
  (qb "DimensionProperty", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "AttributeProperty", rdfType, rdfs "Class"),
  (qb "AttributeProperty", rdfType, owl "Class"),
  (qb "AttributeProperty", rdfs "label", .lit "Attribute property" (nsRdf ++ "langString") "en"),
  (qb "AttributeProperty", rdfs "comment", .lit "The class of components which represent attributes of observations in the cube, e.g. unit of measurement" (nsRdf ++ "langString") "en"),
  (qb "AttributeProperty", rdfs "subClassOf", qb "ComponentProperty"),
  (qb "AttributeProperty", owl "disjointWith", qb "MeasureProperty"),
  (qb "AttributeProperty", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "MeasureProperty", rdfType, rdfs "Class"),
  (qb "MeasureProperty", rdfType, owl "Class"),
  (qb "MeasureProperty", rdfs "label", .lit "Measure property" (nsRdf ++ "langString") "en"),
  (qb "MeasureProperty", rdfs "comment", .lit "The class of components which represent the measured value of the phenomenon being observed" (nsRdf ++ "langString") "en"),
  (qb "MeasureProperty", rdfs "subClassOf", qb "ComponentProperty"),
  (qb "MeasureProperty", owl "disjointWith", qb "AttributeProperty"),
  (qb "MeasureProperty", owl "disjointWith", qb "DimensionProperty"),
  (qb "MeasureProperty", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "CodedProperty", rdfType, rdfs "Class"),
  (qb "CodedProperty", rdfType, owl "Class"),
  (qb "CodedProperty", rdfs "label", .lit "Coded property" (nsRdf ++ "langString") "en"),
  (qb "CodedProperty", rdfs "subClassOf", qb "ComponentProperty"),
  (qb "CodedProperty", rdfs "comment", .lit "Superclass of all coded ComponentProperties" (nsRdf ++ "langString") "en"),
  (qb "CodedProperty", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "measureType", rdfType, qb "DimensionProperty"),
  (qb "measureType", rdfType, rdf "Property"),
  (qb "measureType", rdfs "label", .lit "measure type" (nsRdf ++ "langString") "en"),
  (qb "measureType", rdfs "comment", .lit "Generic measure dimension, the value of this dimension indicates which measure (from the set of measures in the DSD) is being given by the obsValue (or other primary measure)" (nsRdf ++ "langString") "en"),
  (qb "measureType", rdfs "range", qb "MeasureProperty"),
  (qb "measureType", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "DataStructureDefinition", rdfType, rdfs "Class"),
  (qb "DataStructureDefinition", rdfType, owl "Class"),
  (qb "DataStructureDefinition", rdfs "label", .lit "Data structure definition" (nsRdf ++ "langString") "en"),
  (qb "DataStructureDefinition", rdfs "comment", .lit "Defines the structure of a DataSet or slice" (nsRdf ++ "langString") "en"),
  (qb "DataStructureDefinition", rdfs "subClassOf", qb "ComponentSet"),
  (qb "DataStructureDefinition", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "structure", rdfType, rdf "Property"),
  (qb "structure", rdfType, owl "ObjectProperty"),
  (qb "structure", rdfs "label", .lit "structure" (nsRdf ++ "langString") "en"),
  (qb "structure", rdfs "comment", .lit "indicates the structure to which this data set conforms" (nsRdf ++ "langString") "en"),
  (qb "structure", rdfs "domain", qb "DataSet"),
  (qb "structure", rdfs "range", qb "DataStructureDefinition"),
  (qb "structure", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "component", rdfType, rdf "Property"),
  (qb "component", rdfType, owl "ObjectProperty"),
  (qb "component", rdfs "label", .lit "component specification" (nsRdf ++ "langString") "en"),
  (qb "component", rdfs "comment", .lit "indicates a component specification which is included in the structure of the dataset" (nsRdf ++ "langString") "en"),
  (qb "component", rdfs "domain", qb "DataStructureDefinition"),
  (qb "component", rdfs "range", qb "ComponentSpecification"),
  (qb "component", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "ComponentSpecification", rdfType, rdfs "Class"),
  (qb "ComponentSpecification", rdfType, owl "Class"),
  (qb "ComponentSpecification", rdfs "label", .lit "Component specification" (nsRdf ++ "langString") "en"),
  (qb "ComponentSpecification", rdfs "comment", .lit "Used to define properties of a component (attribute, dimension etc) which are specific to its usage in a DSD." (nsRdf ++ "langString") "en"),
  (qb "ComponentSpecification", rdfs "subClassOf", qb "ComponentSet"),
  (qb "ComponentSpecification", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "ComponentSet", rdfType, rdfs "Class"),
  (qb "ComponentSet", rdfType, owl "Class"),
  (qb "ComponentSet", rdfs "label", .lit "Component set" (nsRdf ++ "langString") "en"),
  (qb "ComponentSet", rdfs "comment", .lit "Abstract class of things which reference one or more ComponentProperties" (nsRdf ++ "langString") "en"),
  (qb "ComponentSet", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "componentProperty", rdfType, rdf "Property"),
  (qb "componentProperty", rdfType, owl "ObjectProperty"),
  (qb "componentProperty", rdfs "label", .lit "component" (nsRdf ++ "langString") "en"),
  (qb "componentProperty", rdfs "comment", .lit "indicates a ComponentProperty (i.e. attribute/dimension) expected on a DataSet, or a dimension fixed in a SliceKey" (nsRdf ++ "langString") "en"),
  (qb "componentProperty", rdfs "domain", qb "ComponentSet"),
  (qb "componentProperty", rdfs "range", qb "ComponentProperty"),
  (qb "componentProperty", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "order", rdfType, rdf "Property"),
  (qb "order", rdfType, owl "DatatypeProperty"),
  (qb "order", rdfs "label", .lit "order" (nsRdf ++ "langString") "en"),
  (qb "order", rdfs "comment", .lit "indicates a priority order for the components of sets with this structure, used to guide presentations - lower order numbers come before higher numbers, un-numbered components come last" (nsRdf ++ "langString") "en"),
  (qb "order", rdfs "domain", qb "ComponentSpecification"),
  (qb "order", rdfs "range", xsd "int"),
  (qb "order", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "componentRequired", rdfType, rdf "Property"),
  (qb "componentRequired", rdfType, owl "DatatypeProperty"),
  (qb "componentRequired", rdfs "label", .lit "component required" (nsRdf ++ "langString") "en"),
  (qb "componentRequired", rdfs "comment", .lit "Indicates whether a component property is required (true) or optional (false) in the context of a DSD. Only applicable\n    to components correspond to an attribute. Defaults to false (optional)." (nsRdf ++ "langString") "en"),
  (qb "componentRequired", rdfs "domain", qb "ComponentSpecification"),
  (qb "componentRequired", rdfs "range", xsd "boolean"),
  (qb "componentRequired", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "componentAttachment", rdfType, rdf "Property"),
  (qb "componentAttachment", rdfs "label", .lit "component attachment" (nsRdf ++ "langString") "en"),
  (qb "componentAttachment", rdfs "comment", .lit "Indicates the level at which the component property should be attached, this might an qb:DataSet, qb:Slice or qb:Observation, or a qb:MeasureProperty." (nsRdf ++ "langString") "en"),
  (qb "componentAttachment", rdfs "domain", qb "ComponentSpecification"),
  (qb "componentAttachment", rdfs "range", rdfs "Class"),
  (qb "componentAttachment", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "dimension", rdfType, rdf "Property"),
  (qb "dimension", rdfType, owl "ObjectProperty"),
  (qb "dimension", rdfs "label", .lit "dimension" (nsRdf ++ "langString") "en"),
  (qb "dimension", rdfs "comment", .lit "An alternative to qb:componentProperty which makes explicit that the component is a dimension" (nsRdf ++ "langString") "en"),
  (qb "dimension", rdfs "subPropertyOf", qb "componentProperty"),
  (qb "dimension", rdfs "range", qb "DimensionProperty"),
  (qb "dimension", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "measure", rdfType, rdf "Property"),
  (qb "measure", rdfType, owl "ObjectProperty"),
  (qb "measure", rdfs "label", .lit "measure" (nsRdf ++ "langString") "en"),
  (qb "measure", rdfs "comment", .lit "An alternative to qb:componentProperty which makes explicit that the component is a measure" (nsRdf ++ "langString") "en"),
  (qb "measure", rdfs "subPropertyOf", qb "componentProperty"),
  (qb "measure", rdfs "range", qb "MeasureProperty"),
  (qb "measure", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "attribute", rdfType, rdf "Property"),
  (qb "attribute", rdfType, owl "ObjectProperty"),
  (qb "attribute", rdfs "label", .lit "attribute" (nsRdf ++ "langString") "en"),
  (qb "attribute", rdfs "comment", .lit "An alternative to qb:componentProperty which makes explicit that the component is a attribute" (nsRdf ++ "langString") "en"),
  (qb "attribute", rdfs "subPropertyOf", qb "componentProperty"),
  (qb "attribute", rdfs "range", qb "AttributeProperty"),
  (qb "attribute", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "measureDimension", rdfType, rdf "Property"),
  (qb "measureDimension", rdfType, owl "ObjectProperty"),
  (qb "measureDimension", rdfs "label", .lit "measure dimension" (nsRdf ++ "langString") "en"),
  (qb "measureDimension", rdfs "comment", .lit "An alternative to qb:componentProperty which makes explicit that the component is a measure dimension" (nsRdf ++ "langString") "en"),
  (qb "measureDimension", rdfs "subPropertyOf", qb "componentProperty"),
  (qb "measureDimension", rdfs "range", qb "DimensionProperty"),
  (qb "measureDimension", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "SliceKey", rdfType, rdfs "Class"),
  (qb "SliceKey", rdfType, owl "Class"),
  (qb "SliceKey", rdfs "label", .lit "Slice key" (nsRdf ++ "langString") "en"),
  (qb "SliceKey", rdfs "comment", .lit "Denotes a subset of the component properties of a DataSet which are fixed in the corresponding slices" (nsRdf ++ "langString") "en"),
  (qb "SliceKey", rdfs "subClassOf", qb "ComponentSet"),
  (qb "SliceKey", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "sliceStructure", rdfType, rdf "Property"),
  (qb "sliceStructure", rdfType, owl "ObjectProperty"),
  (qb "sliceStructure", rdfs "label", .lit "slice structure" (nsRdf ++ "langString") "en"),
  (qb "sliceStructure", rdfs "comment", .lit "indicates the sub-key corresponding to this slice" (nsRdf ++ "langString") "en"),
  (qb "sliceStructure", rdfs "domain", qb "Slice"),
  (qb "sliceStructure", rdfs "range", qb "SliceKey"),
  (qb "sliceStructure", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "sliceKey", rdfType, rdf "Property"),
  (qb "sliceKey", rdfType, owl "ObjectProperty"),
  (qb "sliceKey", rdfs "label", .lit "slice key" (nsRdf ++ "langString") "en"),
  (qb "sliceKey", rdfs "comment", .lit "indicates a slice key which is used for slices in this dataset" (nsRdf ++ "langString") "en"),
  (qb "sliceKey", rdfs "domain", qb "DataStructureDefinition"),
  (qb "sliceKey", rdfs "range", qb "SliceKey"),
  (qb "sliceKey", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "concept", rdfType, rdf "Property"),
  (qb "concept", rdfType, owl "ObjectProperty"),
  (qb "concept", rdfs "label", .lit "concept" (nsRdf ++ "langString") "en"),
  (qb "concept", rdfs "comment", .lit "gives the concept which is being measured or indicated by a ComponentProperty" (nsRdf ++ "langString") "en"),
  (qb "concept", rdfs "domain", qb "ComponentProperty"),
  (qb "concept", rdfs "range", skos "Concept"),
  (qb "concept", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "codeList", rdfType, rdf "Property"),
  (qb "codeList", rdfType, owl "ObjectProperty"),
  (qb "codeList", rdfs "label", .lit "code list" (nsRdf ++ "langString") "en"),
  (qb "codeList", rdfs "comment", .lit "gives the code list associated with a CodedProperty" (nsRdf ++ "langString") "en"),
  (qb "codeList", rdfs "domain", qb "CodedProperty"),
  (.bnode "b7", rdf "first", skos "ConceptScheme"),
  (.bnode "b7", rdf "rest", .bnode "b8"),
  (.bnode "b8", rdf "first", skos "Collection"),
  (.bnode "b8", rdf "rest", .bnode "b9"),
  (.bnode "b9", rdf "first", qb "HierarchicalCodeList"),
  (.bnode "b9", rdf "rest", rdf "nil"),
  (.bnode "b6", owl "unionOf", .bnode "b7"),
  (qb "codeList", rdfs "range", .bnode "b6"),
  (qb "codeList", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "HierarchicalCodeList", rdfType, rdfs "Class"),
  (qb "HierarchicalCodeList", rdfType, owl "Class"),
  (qb "HierarchicalCodeList", rdfs "label", .lit "Hierarchical Code List" (nsRdf ++ "langString") "en"),
  (qb "HierarchicalCodeList", rdfs "comment", .lit "Represents a generalized hierarchy of concepts which can be used for coding. The hierarchy is defined by one or more roots together with a property which relates concepts in the hierarchy to thier child concept .  The same concepts may be members of multiple hierarchies provided that different qb:parentChildProperty values are used for each hierarchy." (nsRdf ++ "langString") "en"),
  (qb "HierarchicalCodeList", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "hierarchyRoot", rdfType, rdf "Property"),
  (qb "hierarchyRoot", rdfType, owl "ObjectProperty"),
  (qb "hierarchyRoot", rdfs "domain", qb "HierarchicalCodeList"),
  (qb "hierarchyRoot", rdfs "comment", .lit "Specifies a root of the hierarchy. A hierarchy may have multiple roots but must have at least one." (nsRdf ++ "langString") "en"),
  (qb "hierarchyRoot", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube"),
  (qb "parentChildProperty", rdfType, rdf "Property"),
  (qb "parentChildProperty", rdfType, owl "ObjectProperty"),
  (qb "parentChildProperty", rdfs "label", .lit "parent-child property" (nsRdf ++ "langString") "en"),
  (qb "parentChildProperty", rdfs "domain", qb "HierarchicalCodeList"),
  (qb "parentChildProperty", rdfs "range", rdf "Property"),
  (qb "parentChildProperty", rdfs "comment", .lit "Specifies a property which relates a parent concept in the hierarchy to a child concept." (nsRdf ++ "langString") "en"),
  (qb "parentChildProperty", rdfs "isDefinedBy", .iri "http://purl.org/linked-data/cube")]

/-! ## Section 1.1: the vocabulary index -/

/-- 1.1 "Classes:" (in the order of the document). -/
def indexClasses : List String :=
  ["Attachable", "AttributeProperty", "CodedProperty", "ComponentProperty", "ComponentSet",
   "ComponentSpecification", "DataSet", "DataStructureDefinition", "DimensionProperty",
   "HierarchicalCodeList", "MeasureProperty", "Observation", "Slice", "ObservationGroup",
   "SliceKey"]

/-- 1.1 "Properties:" (in the order of the document). -/
def indexProperties : List String :=
  ["attribute", "codeList", "component", "componentAttachment", "componentProperty",
   "componentRequired", "concept", "dataSet", "dimension", "hierarchyRoot", "measure",
   "measureDimension", "measureType", "observation", "observationGroup", "order",
   "parentChildProperty", "slice", "sliceKey", "sliceStructure", "structure"]

def sameSet {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.all ys.contains && ys.all xs.contains

def docNames (k : TermKind) : List String :=
  (docTerms.filter (fun d => d.kind == k)).map (fun d => d.name)

/-! ## Section 12: reading the same information from an RDF graph -/

/-- Objects of the triples with subject `s` and predicate `p`. -/
def objs (g : Graph) (s p : Term) : List Term :=
  g.filterMap (fun t => if t.1 == s && t.2.1 == p then some t.2.2 else none)

/-- The items of an RDF collection (`rdf:first`/`rdf:rest`), with fuel. -/
def rdfListItems (g : Graph) : Nat → Term → List Term
  | 0, _ => []
  | n + 1, t =>
    if t == rdf "nil" then []
    else match objs g t (rdf "first"), objs g t (rdf "rest") with
      | [x], [r] => x :: rdfListItems g n r
      | _, _ => []

def lexOf : Term → String
  | .lit l _ _ => l
  | _ => ""

/-- The `rdfs:range` of a term in a graph, with the `owl:unionOf` form of the document. -/
def graphRange (g : Graph) (s : Term) : Rng :=
  match objs g s (rdfs "range") with
  | [t] => match objs g t (owl "unionOf") with
    | [l] => .unionOf (rdfListItems g 16 l)
    | _ => .one t
  | _ => .none

/-- The entry of the term `d.name` as read from the graph `g`. -/
def graphEntry (g : Graph) (d : DocTerm) : DocTerm :=
  let s := qb d.name
  { name := d.name, kind := d.kind,
    subClassOf := objs g s (rdfs "subClassOf"),
    subPropertyOf := objs g s (rdfs "subPropertyOf"),
    equivalent := objs g s (owl "equivalentClass") ++ objs g s (owl "equivalentProperty"),
    domain := objs g s (rdfs "domain"),
    range := graphRange g s,
    comment := match objs g s (rdfs "comment") with
      | t :: _ => lexOf t
      | [] => "" }

def rngSame : Rng → Rng → Bool
  | .none, .none => true
  | .one a, .one b => a == b
  | .unionOf a, .unionOf b => sameSet a b
  | _, _ => false

/-- The structural fields in which an entry of the document differs from the file. -/
def structuralDiff (a b : DocTerm) : List String :=
  (if sameSet a.subClassOf b.subClassOf then [] else ["subClassOf"]) ++
  (if sameSet a.subPropertyOf b.subPropertyOf then [] else ["subPropertyOf"]) ++
  (if sameSet a.equivalent b.equivalent then [] else ["equivalent"]) ++
  (if sameSet a.domain b.domain then [] else ["domain"]) ++
  (if rngSame a.range b.range then [] else ["range"])

/-- All (term, field) pairs in which the document and the file differ structurally. -/
def structuralDiffs : List (String × String) :=
  docTerms.flatMap (fun d => (structuralDiff d (graphEntry cubeTtl d)).map (fun f => (d.name, f)))

/-- Terms whose comment in the document is not literally the comment of the file. -/
def commentDiffs : List String :=
  (docTerms.filter (fun d => d.comment != (graphEntry cubeTtl d).comment)).map (fun d => d.name)

/-- Comment text up to letter case, spacing and punctuation. -/
def normComment (s : String) : String :=
  String.ofList ((s.toList.filter Char.isAlphanum).map Char.toLower)

/-- Terms whose comments differ in more than case, spacing and punctuation. -/
def commentDiffsNormalized : List String :=
  (docTerms.filter (fun d => normComment d.comment != normComment (graphEntry cubeTtl d).comment)).map
    (fun d => d.name)

/-- The structural statements of section 12 as triples (the `owl:unionOf` range of
`qb:codeList` is compared separately, `structuralDiffs`). -/
def docGraph : Graph :=
  docTerms.flatMap (fun d =>
    let s := qb d.name
    d.subClassOf.map (fun o => (s, rdfs "subClassOf", o)) ++
    d.subPropertyOf.map (fun o => (s, rdfs "subPropertyOf", o)) ++
    d.equivalent.map (fun o => (s, if d.kind == .cls then owl "equivalentClass"
                                   else owl "equivalentProperty", o)) ++
    d.domain.map (fun o => (s, rdfs "domain", o)) ++
    (match d.range with
     | .one t => [(s, rdfs "range", t)]
     | _ => []))

def structPreds : List Term :=
  [rdfs "subClassOf", rdfs "subPropertyOf", owl "equivalentClass", owl "equivalentProperty",
   rdfs "domain", rdfs "range", owl "disjointWith"]

/-- Structural triples of the file that the document does not state. -/
def fileOnly : Graph :=
  (cubeTtl.filter (fun t => structPreds.contains t.2.1 && !(docGraph.contains t)))

/-- Structural statements of the document that the file lacks. -/
def docOnly : Graph :=
  docGraph.filter (fun t => !(cubeTtl.contains t))

/-- The classes and properties are typed in the file as `rdfs:Class` / `rdf:Property`. -/
def typedInFile : Bool :=
  docTerms.all (fun d =>
    cubeTtl.contains (qb d.name, rdfType, if d.kind == .cls then rdfs "Class" else rdf "Property"))

/-- Pairs of classes that the file declares `owl:disjointWith`; the document does not state
them (Observation 3). -/
def fileDisjointPairs : List (Term × Term) :=
  (cubeTtl.filter (fun t => t.2.1 == owl "disjointWith")).map (fun t => (t.1, t.2.2))

/-! ## The meaning of the vocabulary: the RDFS rules it relies on (sections 10 and 12)

The document says (section 10.1) that the closure operations of Phase 1 "are implied by the
RDFS semantics of the Data Cube vocabulary" and that processors "MAY apply full RDFS closure".
RDFS semantics belongs to another specification; here is the fragment of the RDFS entailment
rules that the domains, ranges, `rdfs:subClassOf` and `rdfs:subPropertyOf` statements of the
vocabulary use (rules rdfs2, rdfs3, rdfs5, rdfs7, rdfs9, rdfs11 of RDF Semantics, section 7.3),
with the schema triples taken from the graph itself. -/

def isPred (p : Term) (t : Triple) : Bool := t.2.1 == p

/-- One round of rdfs2, rdfs3, rdfs5, rdfs7, rdfs9, rdfs11. -/
def rdfsStep (g : Graph) : Graph :=
  let dom := g.filter (isPred (rdfs "domain"))
  let rng := g.filter (isPred (rdfs "range"))
  let sp := g.filter (isPred (rdfs "subPropertyOf"))
  let sc := g.filter (isPred (rdfs "subClassOf"))
  let tys := g.filter (isPred rdfType)
  let r2 := dom.flatMap (fun d =>
    g.filterMap (fun t => if t.2.1 == d.1 then some (t.1, rdfType, d.2.2) else none))
  let r3 := rng.flatMap (fun d =>
    g.filterMap (fun t => if t.2.1 == d.1 then some (t.2.2, rdfType, d.2.2) else none))
  let r5 := sp.flatMap (fun a =>
    sp.filterMap (fun b => if a.2.2 == b.1 then some (a.1, rdfs "subPropertyOf", b.2.2) else none))
  let r7 := sp.flatMap (fun a =>
    g.filterMap (fun t => if t.2.1 == a.1 then some (t.1, a.2.2, t.2.2) else none))
  let r9 := sc.flatMap (fun a =>
    tys.filterMap (fun t => if t.2.2 == a.1 then some (t.1, rdfType, a.2.2) else none))
  let r11 := sc.flatMap (fun a =>
    sc.filterMap (fun b => if a.2.2 == b.1 then some (a.1, rdfs "subClassOf", b.2.2) else none))
  g.addAll (r2 ++ r3 ++ r5 ++ r7 ++ r9 ++ r11)

/-- The closure under `rdfsStep`, with `fuel` rounds (modelling note: three rounds reach the
fixpoint on the vocabulary and on the examples; the fixpoint is checked in the examples). -/
def rdfsClosure : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g =>
    let g' := rdfsStep g
    if g'.length == g.length then g else rdfsClosure n g'

/-- `g` is a fixpoint of the rules. -/
def rdfsClosed (g : Graph) : Bool := (rdfsStep g).length == g.length

/-- The two statements of the file about disjointness read as a check (the file is stricter
than the document): a resource that has two disjoint types after RDFS closure. -/
def disjointViolations (g : Graph) : List Term :=
  fileDisjointPairs.flatMap (fun (a, b) =>
    (g.filter (fun t => t.2.1 == rdfType && t.2.2 == a)).filterMap (fun t =>
      if g.contains (t.1, rdfType, b) then some t.1 else none))

end Owl2Verify.SemWeb.Full.DataCube
