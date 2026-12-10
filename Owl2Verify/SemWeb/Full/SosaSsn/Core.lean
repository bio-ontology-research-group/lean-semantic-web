import Owl2Verify.SemWeb.Full.SosaSsn.Syntax

/-!
# SOSA / SSN full translation, part 2: the ontologies as data

Generated mechanically from the Turtle files served at http://www.w3.org/ns/sosa/,
http://www.w3.org/ns/ssn/, http://www.w3.org/ns/ssn/systems/ and http://www.w3.org/ns/sosa/sampling/
(the files the specification cites as its ontology graphs), then checked by counting against the
document text (see the coverage file).  Every class, property and axiom of each file is one `Ax`
below, in file order, grouped by the document section that specifies the term.
Not transcribed: `rdfs:isDefinedBy`, the blank-node `dcterms:creator` structure (kept as a string),
`voaf:Vocabulary` typing and the `owl:imports` triples (these are the `imports` field of `Onto`).
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

/-- The ontology `http://www.w3.org/ns/sosa/` (module file `sosa.ttl`). -/
def sosaOnto : Onto where
  iri := "http://www.w3.org/ns/sosa/"
  imports := []
  axioms := [
    -- ontology header / external declarations
    .decl .cls (⟨.foaf, "Agent"⟩),
    .decl .aprop (⟨.foaf, "name"⟩),
    .decl .cls (⟨.voaf, "Vocabulary"⟩),
    .decl .aprop (⟨.dcterms, "title"⟩),
    .decl .aprop (⟨.dcterms, "description"⟩),
    .decl .aprop (⟨.dcterms, "rights"⟩),
    .decl .aprop (⟨.dcterms, "license"⟩),
    .decl .aprop (⟨.dcterms, "created"⟩),
    .decl .aprop (⟨.dcterms, "creator"⟩),
    .decl .aprop (⟨.skos, "definition"⟩),
    .decl .aprop (⟨.skos, "example"⟩),
    .decl .aprop (⟨.skos, "note"⟩),
    .decl .aprop (⟨.vann, "preferredNamespacePrefix"⟩),
    .decl .aprop (⟨.vann, "preferredNamespaceUri"⟩),
    .decl .aprop (⟨.schema, "domainIncludes"⟩),
    .decl .aprop (⟨.schema, "rangeIncludes"⟩),
    .decl .cls (⟨.time, "TemporalEntity"⟩),
    -- sosa:
    .decl .onto (⟨.sosa, ""⟩),
    .annot (⟨.sosa, ""⟩) (⟨.dcterms, "title"⟩) "Sensor, Observation, Sample, and Actuator (SOSA) Ontology",
    .annot (⟨.sosa, ""⟩) (⟨.dcterms, "description"⟩) "This ontology is based on the SSN Ontology by the W3C Semantic Sensor Networks Incubator Group (SSN-XG), together with considerations from the W3C/OGC Spatial Data on the Web Working Group.",
    .annot (⟨.sosa, ""⟩) (⟨.dcterms, "creator"⟩) "W3C/OGC Spatial Data on the Web Working Group",
    .annot (⟨.sosa, ""⟩) (⟨.dcterms, "rights"⟩) "Copyright 2017 W3C/OGC.",
    .annot (⟨.sosa, ""⟩) (⟨.dcterms, "license"⟩) "http://www.w3.org/Consortium/Legal/2015/copyright-software-and-document",
    .annot (⟨.sosa, ""⟩) (⟨.dcterms, "license"⟩) "http://www.opengeospatial.org/ogc/Software",
    .annot (⟨.sosa, ""⟩) (⟨.dcterms, "created"⟩) "2017-04-17",
    .annot (⟨.sosa, ""⟩) (⟨.vann, "preferredNamespacePrefix"⟩) "sosa",
    .annot (⟨.sosa, ""⟩) (⟨.vann, "preferredNamespaceUri"⟩) "http://www.w3.org/ns/sosa/",
    -- §4.6.2.1 sosa:FeatureOfInterest
    .decl .cls (⟨.sosa, "FeatureOfInterest"⟩),
    .annot (⟨.sosa, "FeatureOfInterest"⟩) (⟨.rdfs, "label"⟩) "Feature Of Interest",
    .annot (⟨.sosa, "FeatureOfInterest"⟩) (⟨.skos, "definition"⟩) "The thing whose property is being estimated or calculated in the course of an Observation to arrive at a Result or whose property is being manipulated by an Actuator, or which is being sampled or transformed in an act of Sampling.",
    .annot (⟨.sosa, "FeatureOfInterest"⟩) (⟨.skos, "example"⟩) "When measuring the height of a tree, the height is the observed ObservableProperty, 20m may be the Result of the Observation, and the tree is the FeatureOfInterest. A window is a FeatureOfInterest for an automatic window control Actuator.",
    -- §4.3.2.1 sosa:ObservableProperty
    .decl .cls (⟨.sosa, "ObservableProperty"⟩),
    .annot (⟨.sosa, "ObservableProperty"⟩) (⟨.rdfs, "label"⟩) "Observable Property",
    .annot (⟨.sosa, "ObservableProperty"⟩) (⟨.skos, "definition"⟩) "An observable quality (property, characteristic) of a FeatureOfInterest.",
    .annot (⟨.sosa, "ObservableProperty"⟩) (⟨.skos, "example"⟩) "The height of a tree, the depth of a water body, or the temperature of a surface are examples of observable properties, while the value of a classic car is not (directly) observable but asserted.",
    -- §4.4.2.1 sosa:ActuatableProperty
    .decl .cls (⟨.sosa, "ActuatableProperty"⟩),
    .annot (⟨.sosa, "ActuatableProperty"⟩) (⟨.rdfs, "label"⟩) "Actuatable Property",
    .annot (⟨.sosa, "ActuatableProperty"⟩) (⟨.skos, "definition"⟩) "An actuatable quality (property, characteristic) of a FeatureOfInterest.",
    .annot (⟨.sosa, "ActuatableProperty"⟩) (⟨.skos, "example"⟩) "A window actuator acts by changing the state between a frame and a window. The ability of the window to be opened and closed is its ActuatableProperty.",
    -- §4.5.2.1 sosa:Sample
    .decl .cls (⟨.sosa, "Sample"⟩),
    .annot (⟨.sosa, "Sample"⟩) (⟨.rdfs, "label"⟩) "Sample",
    .annot (⟨.sosa, "Sample"⟩) (⟨.skos, "definition"⟩) "Feature which is intended to be representative of a FeatureOfInterest on which Observations may be made.",
    .annot (⟨.sosa, "Sample"⟩) (⟨.rdfs, "comment"⟩) "Physical samples are sometimes known as 'specimens'.",
    .annot (⟨.sosa, "Sample"⟩) (⟨.rdfs, "comment"⟩) "A Sample is the result from an act of Sampling.",
    .annot (⟨.sosa, "Sample"⟩) (⟨.rdfs, "comment"⟩) "Samples are artifacts of an observational strategy, and have no significant function outside of their role in the observation process. The characteristics of the samples themselves are of little interest, except perhaps to the manager of a sampling campaign.\n\nA Sample is intended to sample some FatureOfInterest, so there is an expectation of at least one isSampleOf property. However, in some cases the identity, and even the exact type, of the sampled feature may not be known when observations are made using the sampling features.",
    .annot (⟨.sosa, "Sample"⟩) (⟨.skos, "example"⟩) "A 'station' is essentially an identifiable locality where a sensor system or Procedure may be deployed and an observation made. In the context of the observation model, it connotes the 'world in the vicinity of the station', so the observed properties relate to the physical medium at the station, and not to any physical artifact such as a mooring, buoy, benchmark, monument, well, etc.",
    .annot (⟨.sosa, "Sample"⟩) (⟨.skos, "example"⟩) "A statistical sample is often designed to be characteristic of an entire population, so that observations can be made regarding the sample that provide a good estimate of the properties of the population.",
    .annot (⟨.sosa, "Sample"⟩) (⟨.skos, "note"⟩) "A transient sample, such as a ships-track or flight-line, might be identified and described, but is unlikely to be revisited exactly.",
    -- §4.5.2.2 sosa:hasSample
    .decl .oprop (⟨.sosa, "hasSample"⟩),
    .annot (⟨.sosa, "hasSample"⟩) (⟨.rdfs, "label"⟩) "has sample",
    .annot (⟨.sosa, "hasSample"⟩) (⟨.skos, "definition"⟩) "Relation between a FeatureOfInterest and the Sample used to represent it.",
    .domainIncludes (⟨.sosa, "hasSample"⟩) (⟨.sosa, "FeatureOfInterest"⟩),
    .rangeIncludes (⟨.sosa, "hasSample"⟩) (⟨.sosa, "Sample"⟩),
    .inverseOf (⟨.sosa, "hasSample"⟩) (⟨.sosa, "isSampleOf"⟩),
    -- §4.5.2.3 sosa:isSampleOf
    .decl .oprop (⟨.sosa, "isSampleOf"⟩),
    .annot (⟨.sosa, "isSampleOf"⟩) (⟨.rdfs, "label"⟩) "is sample of",
    .annot (⟨.sosa, "isSampleOf"⟩) (⟨.skos, "definition"⟩) "Relation from a Sample to the FeatureOfInterest that it is intended to be representative of.",
    .domainIncludes (⟨.sosa, "isSampleOf"⟩) (⟨.sosa, "Sample"⟩),
    .rangeIncludes (⟨.sosa, "isSampleOf"⟩) (⟨.sosa, "FeatureOfInterest"⟩),
    .inverseOf (⟨.sosa, "isSampleOf"⟩) (⟨.sosa, "hasSample"⟩),
    -- §4.9.2.1 sosa:Platform
    .decl .cls (⟨.sosa, "Platform"⟩),
    .annot (⟨.sosa, "Platform"⟩) (⟨.rdfs, "label"⟩) "Platform",
    .annot (⟨.sosa, "Platform"⟩) (⟨.skos, "definition"⟩) "A Platform is an entity that hosts other entities, particularly Sensors, Actuators, Samplers, and other Platforms.",
    .annot (⟨.sosa, "Platform"⟩) (⟨.skos, "example"⟩) "A post, buoy, vehicle, ship, aircraft, satellite, cell-phone, human or animal may act as platforms for (technical or biological) sensors or actuators.",
    -- §4.9.2.2 sosa:hosts
    .decl .oprop (⟨.sosa, "hosts"⟩),
    .annot (⟨.sosa, "hosts"⟩) (⟨.rdfs, "label"⟩) "hosts",
    .annot (⟨.sosa, "hosts"⟩) (⟨.skos, "definition"⟩) "Relation between a Platform and a Sensor, Actuator, Sampler, or Platform, hosted or mounted on it.",
    .domainIncludes (⟨.sosa, "hosts"⟩) (⟨.sosa, "Platform"⟩),
    .rangeIncludes (⟨.sosa, "hosts"⟩) (⟨.sosa, "Actuator"⟩),
    .rangeIncludes (⟨.sosa, "hosts"⟩) (⟨.sosa, "Sensor"⟩),
    .rangeIncludes (⟨.sosa, "hosts"⟩) (⟨.sosa, "Sampler"⟩),
    .rangeIncludes (⟨.sosa, "hosts"⟩) (⟨.sosa, "Platform"⟩),
    .inverseOf (⟨.sosa, "hosts"⟩) (⟨.sosa, "isHostedBy"⟩),
    -- §4.9.2.3 sosa:isHostedBy
    .decl .oprop (⟨.sosa, "isHostedBy"⟩),
    .annot (⟨.sosa, "isHostedBy"⟩) (⟨.rdfs, "label"⟩) "is hosted by",
    .annot (⟨.sosa, "isHostedBy"⟩) (⟨.skos, "definition"⟩) "Relation between a Sensor, Actuator, Sampler, or Platform, and the Platform that it is mounted on or hosted by.",
    .domainIncludes (⟨.sosa, "isHostedBy"⟩) (⟨.sosa, "Actuator"⟩),
    .domainIncludes (⟨.sosa, "isHostedBy"⟩) (⟨.sosa, "Sensor"⟩),
    .domainIncludes (⟨.sosa, "isHostedBy"⟩) (⟨.sosa, "Sampler"⟩),
    .domainIncludes (⟨.sosa, "isHostedBy"⟩) (⟨.sosa, "Platform"⟩),
    .rangeIncludes (⟨.sosa, "isHostedBy"⟩) (⟨.sosa, "Platform"⟩),
    .inverseOf (⟨.sosa, "isHostedBy"⟩) (⟨.sosa, "hosts"⟩),
    -- §4.8.2.1 sosa:Procedure
    .decl .cls (⟨.sosa, "Procedure"⟩),
    .annot (⟨.sosa, "Procedure"⟩) (⟨.rdfs, "label"⟩) "Procedure",
    .annot (⟨.sosa, "Procedure"⟩) (⟨.skos, "definition"⟩) "A workflow, protocol, plan, algorithm, or computational method specifying how to make an Observation, create a Sample, or make a change to the state of the world (via an Actuator). A Procedure is re-usable, and might be involved in many Observations, Samplings, or Actuations. It explains the steps to be carried out to arrive at reproducible results.",
    .annot (⟨.sosa, "Procedure"⟩) (⟨.skos, "example"⟩) "The measured wind speed differs depending on the height of the sensor above the surface, e.g., due to friction. Consequently, procedures for measuring wind speed define a standard height for anemometers above ground, typically 10m for meteorological measures and 2m in Agrometeorology. This definition of height, sensor placement, and so forth are defined by the Procedure.",
    .annot (⟨.sosa, "Procedure"⟩) (⟨.skos, "note"⟩) "Many observations may be created via the same Procedure, the same way as many tables are assembled using the same instructions (as information objects, not their concrete realization).",
    -- §4.3.2.5 sosa:Sensor
    .decl .cls (⟨.sosa, "Sensor"⟩),
    .annot (⟨.sosa, "Sensor"⟩) (⟨.rdfs, "label"⟩) "Sensor",
    .annot (⟨.sosa, "Sensor"⟩) (⟨.skos, "definition"⟩) "Device, agent (including humans), or software (simulation) involved in, or implementing, a Procedure. Sensors respond to a stimulus, e.g., a change in the environment, or input data composed from the results of prior Observations, and generate a Result. Sensors can be hosted by Platforms.",
    .annot (⟨.sosa, "Sensor"⟩) (⟨.skos, "example"⟩) "Accelerometers, gyroscopes, barometers, magnetometers, and so forth are Sensors that are typically mounted on a modern smart phone (which acts as Platform). Other examples of sensors include the human eyes.",
    -- §4.3.2.6 sosa:observes
    .decl .oprop (⟨.sosa, "observes"⟩),
    .annot (⟨.sosa, "observes"⟩) (⟨.rdfs, "label"⟩) "observes",
    .annot (⟨.sosa, "observes"⟩) (⟨.skos, "definition"⟩) "Relation between a Sensor and an ObservableProperty that it is capable of sensing.",
    .domainIncludes (⟨.sosa, "observes"⟩) (⟨.sosa, "Sensor"⟩),
    .rangeIncludes (⟨.sosa, "observes"⟩) (⟨.sosa, "ObservableProperty"⟩),
    .inverseOf (⟨.sosa, "observes"⟩) (⟨.sosa, "isObservedBy"⟩),
    -- §4.3.2.7 sosa:isObservedBy
    .decl .oprop (⟨.sosa, "isObservedBy"⟩),
    .annot (⟨.sosa, "isObservedBy"⟩) (⟨.rdfs, "label"⟩) "is observed by",
    .annot (⟨.sosa, "isObservedBy"⟩) (⟨.skos, "definition"⟩) "Relation between an ObservableProperty and the Sensor able to observe it.",
    .domainIncludes (⟨.sosa, "isObservedBy"⟩) (⟨.sosa, "ObservableProperty"⟩),
    .rangeIncludes (⟨.sosa, "isObservedBy"⟩) (⟨.sosa, "Sensor"⟩),
    .inverseOf (⟨.sosa, "isObservedBy"⟩) (⟨.sosa, "observes"⟩),
    -- §4.4.2.5 sosa:Actuator
    .decl .cls (⟨.sosa, "Actuator"⟩),
    .annot (⟨.sosa, "Actuator"⟩) (⟨.rdfs, "label"⟩) "Actuator",
    .annot (⟨.sosa, "Actuator"⟩) (⟨.skos, "definition"⟩) "A device that is used by, or implements, an (Actuation) Procedure that changes the state of the world.",
    .annot (⟨.sosa, "Actuator"⟩) (⟨.skos, "example"⟩) "A window actuator for automatic window control, i.e., opening or closing the window.",
    -- §4.5.2.5 sosa:Sampler
    .decl .cls (⟨.sosa, "Sampler"⟩),
    .annot (⟨.sosa, "Sampler"⟩) (⟨.rdfs, "label"⟩) "Sampler",
    .annot (⟨.sosa, "Sampler"⟩) (⟨.skos, "definition"⟩) "A device that is used by, or implements, a Sampling Procedure to create or transform one or more samples.",
    .annot (⟨.sosa, "Sampler"⟩) (⟨.skos, "example"⟩) "A ball mill, diamond drill, hammer, hypodermic syringe and needle, image Sensor or a soil auger can all act as sampling devices (i.e., be Samplers). However, sometimes the distinction between the Sampler and the Sensor is not evident, as they are packaged as a unit. A Sampler need not be a physical device.",
    -- §4.8.2.2 sosa:usedProcedure
    .decl .oprop (⟨.sosa, "usedProcedure"⟩),
    .annot (⟨.sosa, "usedProcedure"⟩) (⟨.rdfs, "label"⟩) "used procedure",
    .annot (⟨.sosa, "usedProcedure"⟩) (⟨.skos, "definition"⟩) "A relation to link to a re-usable Procedure used in making an Observation, an Actuation, or a Sample, typically through a Sensor, Actuator or Sampler.",
    .domainIncludes (⟨.sosa, "usedProcedure"⟩) (⟨.sosa, "Actuation"⟩),
    .domainIncludes (⟨.sosa, "usedProcedure"⟩) (⟨.sosa, "Observation"⟩),
    .domainIncludes (⟨.sosa, "usedProcedure"⟩) (⟨.sosa, "Sampling"⟩),
    .rangeIncludes (⟨.sosa, "usedProcedure"⟩) (⟨.sosa, "Procedure"⟩),
    -- §4.6.2.2 sosa:hasFeatureOfInterest
    .decl .oprop (⟨.sosa, "hasFeatureOfInterest"⟩),
    .annot (⟨.sosa, "hasFeatureOfInterest"⟩) (⟨.rdfs, "label"⟩) "has feature of interest",
    .annot (⟨.sosa, "hasFeatureOfInterest"⟩) (⟨.skos, "definition"⟩) "A relation between an Observation and the entity whose quality was observed, or between an Actuation and the entity whose property was modified, or between an act of Sampling and the entity that was sampled.",
    .annot (⟨.sosa, "hasFeatureOfInterest"⟩) (⟨.skos, "example"⟩) "For example, in an Observation of the weight of a person, the FeatureOfInterest is the person and the property is its weight.",
    .domainIncludes (⟨.sosa, "hasFeatureOfInterest"⟩) (⟨.sosa, "Observation"⟩),
    .domainIncludes (⟨.sosa, "hasFeatureOfInterest"⟩) (⟨.sosa, "Actuation"⟩),
    .domainIncludes (⟨.sosa, "hasFeatureOfInterest"⟩) (⟨.sosa, "Sampling"⟩),
    .rangeIncludes (⟨.sosa, "hasFeatureOfInterest"⟩) (⟨.sosa, "FeatureOfInterest"⟩),
    .rangeIncludes (⟨.sosa, "hasFeatureOfInterest"⟩) (⟨.sosa, "Sample"⟩),
    .inverseOf (⟨.sosa, "hasFeatureOfInterest"⟩) (⟨.sosa, "isFeatureOfInterestOf"⟩),
    -- §4.6.2.3 sosa:isFeatureOfInterestOf
    .decl .oprop (⟨.sosa, "isFeatureOfInterestOf"⟩),
    .annot (⟨.sosa, "isFeatureOfInterestOf"⟩) (⟨.rdfs, "label"⟩) "is feature of interest of",
    .annot (⟨.sosa, "isFeatureOfInterestOf"⟩) (⟨.skos, "definition"⟩) "A relation between a FeatureOfInterest and an Observation about it, an Actuation acting on it, or an act of Sampling that sampled it.",
    .domainIncludes (⟨.sosa, "isFeatureOfInterestOf"⟩) (⟨.sosa, "FeatureOfInterest"⟩),
    .domainIncludes (⟨.sosa, "isFeatureOfInterestOf"⟩) (⟨.sosa, "Sample"⟩),
    .rangeIncludes (⟨.sosa, "isFeatureOfInterestOf"⟩) (⟨.sosa, "Observation"⟩),
    .rangeIncludes (⟨.sosa, "isFeatureOfInterestOf"⟩) (⟨.sosa, "Actuation"⟩),
    .rangeIncludes (⟨.sosa, "isFeatureOfInterestOf"⟩) (⟨.sosa, "Sampling"⟩),
    .inverseOf (⟨.sosa, "isFeatureOfInterestOf"⟩) (⟨.sosa, "hasFeatureOfInterest"⟩),
    -- §4.3.2.2 sosa:Observation
    .decl .cls (⟨.sosa, "Observation"⟩),
    .annot (⟨.sosa, "Observation"⟩) (⟨.rdfs, "label"⟩) "Observation",
    .annot (⟨.sosa, "Observation"⟩) (⟨.skos, "definition"⟩) "Act of carrying out an (Observation) Procedure to estimate or calculate a value of a property of a FeatureOfInterest. Links to a Sensor to describe what made the Observation and how; links to an ObservableProperty to describe what the result is an estimate of, and to a FeatureOfInterest to detail what that property was associated with.",
    .annot (⟨.sosa, "Observation"⟩) (⟨.skos, "example"⟩) "The activity of estimating the intensity of an Earthquake using the Mercalli intensity scale is an Observation as is measuring the moment magnitude, i.e., the energy released by said earthquake.",
    -- §4.3.2.8 sosa:madeObservation
    .decl .oprop (⟨.sosa, "madeObservation"⟩),
    .annot (⟨.sosa, "madeObservation"⟩) (⟨.rdfs, "label"⟩) "made observation",
    .annot (⟨.sosa, "madeObservation"⟩) (⟨.skos, "definition"⟩) "Relation between a Sensor and an Observation made by the Sensor.",
    .domainIncludes (⟨.sosa, "madeObservation"⟩) (⟨.sosa, "Sensor"⟩),
    .rangeIncludes (⟨.sosa, "madeObservation"⟩) (⟨.sosa, "Observation"⟩),
    .inverseOf (⟨.sosa, "madeObservation"⟩) (⟨.sosa, "madeBySensor"⟩),
    -- §4.3.2.9 sosa:madeBySensor
    .decl .oprop (⟨.sosa, "madeBySensor"⟩),
    .annot (⟨.sosa, "madeBySensor"⟩) (⟨.rdfs, "label"⟩) "made by sensor",
    .annot (⟨.sosa, "madeBySensor"⟩) (⟨.skos, "definition"⟩) "Relation between an Observation and the Sensor which made the Observation.",
    .domainIncludes (⟨.sosa, "madeBySensor"⟩) (⟨.sosa, "Observation"⟩),
    .rangeIncludes (⟨.sosa, "madeBySensor"⟩) (⟨.sosa, "Sensor"⟩),
    .inverseOf (⟨.sosa, "madeBySensor"⟩) (⟨.sosa, "madeObservation"⟩),
    -- §4.3.2.3 sosa:observedProperty
    .decl .oprop (⟨.sosa, "observedProperty"⟩),
    .annot (⟨.sosa, "observedProperty"⟩) (⟨.rdfs, "label"⟩) "observed property",
    .annot (⟨.sosa, "observedProperty"⟩) (⟨.skos, "definition"⟩) "Relation linking an Observation to the property that was observed. The ObservableProperty should be a property of the FeatureOfInterest (linked by hasFeatureOfInterest) of this Observation.",
    .domainIncludes (⟨.sosa, "observedProperty"⟩) (⟨.sosa, "Observation"⟩),
    .rangeIncludes (⟨.sosa, "observedProperty"⟩) (⟨.sosa, "ObservableProperty"⟩),
    -- §4.4.2.2 sosa:Actuation
    .decl .cls (⟨.sosa, "Actuation"⟩),
    .annot (⟨.sosa, "Actuation"⟩) (⟨.rdfs, "label"⟩) "Actuation",
    .annot (⟨.sosa, "Actuation"⟩) (⟨.skos, "definition"⟩) "An Actuation carries out an (Actuation) Procedure to change the state of the world using an Actuator.",
    .annot (⟨.sosa, "Actuation"⟩) (⟨.skos, "example"⟩) "The activity of automatically closing a window if the temperature in a room drops below 20 degree Celsius. The activity is the Actuation and the device that closes the window is the Actuator. The Procedure is the rule, plan, or specification that defines the conditions that triggers the Actuation, here a drop in temperature. ",
    -- §4.4.2.6 sosa:madeActuation
    .decl .oprop (⟨.sosa, "madeActuation"⟩),
    .annot (⟨.sosa, "madeActuation"⟩) (⟨.rdfs, "label"⟩) "made actuation",
    .annot (⟨.sosa, "madeActuation"⟩) (⟨.skos, "definition"⟩) "Relation between an Actuator and the Actuation it has made.",
    .domainIncludes (⟨.sosa, "madeActuation"⟩) (⟨.sosa, "Actuator"⟩),
    .rangeIncludes (⟨.sosa, "madeActuation"⟩) (⟨.sosa, "Actuation"⟩),
    .inverseOf (⟨.sosa, "madeActuation"⟩) (⟨.sosa, "madeByActuator"⟩),
    -- §4.4.2.7 sosa:madeByActuator
    .decl .oprop (⟨.sosa, "madeByActuator"⟩),
    .annot (⟨.sosa, "madeByActuator"⟩) (⟨.rdfs, "label"⟩) "made by actuator",
    .annot (⟨.sosa, "madeByActuator"⟩) (⟨.skos, "definition"⟩) "Relation linking an Actuation to the Actuator that made that Actuation.",
    .domainIncludes (⟨.sosa, "madeByActuator"⟩) (⟨.sosa, "Actuation"⟩),
    .rangeIncludes (⟨.sosa, "madeByActuator"⟩) (⟨.sosa, "Actuator"⟩),
    .inverseOf (⟨.sosa, "madeByActuator"⟩) (⟨.sosa, "madeActuation"⟩),
    -- §4.4.2.3 sosa:actsOnProperty
    .decl .oprop (⟨.sosa, "actsOnProperty"⟩),
    .annot (⟨.sosa, "actsOnProperty"⟩) (⟨.rdfs, "label"⟩) "acts on property",
    .annot (⟨.sosa, "actsOnProperty"⟩) (⟨.skos, "definition"⟩) "Relation between an Actuation and the property of a FeatureOfInterest it is acting upon.",
    .annot (⟨.sosa, "actsOnProperty"⟩) (⟨.skos, "example"⟩) "In the activity (Actuation) of automatically closing a window if the temperature in a room drops below 20 degrees Celsius, the property on which the Actuator acts upon is the state of the window as it changes from being open to being closed. ",
    .domainIncludes (⟨.sosa, "actsOnProperty"⟩) (⟨.sosa, "Actuation"⟩),
    .rangeIncludes (⟨.sosa, "actsOnProperty"⟩) (⟨.sosa, "ActuatableProperty"⟩),
    .inverseOf (⟨.sosa, "actsOnProperty"⟩) (⟨.sosa, "isActedOnBy"⟩),
    -- §4.4.2.4 sosa:isActedOnBy
    .decl .oprop (⟨.sosa, "isActedOnBy"⟩),
    .annot (⟨.sosa, "isActedOnBy"⟩) (⟨.rdfs, "label"⟩) "is acted on by",
    .annot (⟨.sosa, "isActedOnBy"⟩) (⟨.skos, "definition"⟩) "Relation between an ActuatableProperty of a FeatureOfInterest and an Actuation changing its state.",
    .annot (⟨.sosa, "isActedOnBy"⟩) (⟨.skos, "example"⟩) "In the activity (Actuation) of automatically closing a window if the temperature in a room drops below 20 degrees Celsius, the property on which the Actuator acts upon is the state of the window as it changes from being open to being closed. ",
    .domainIncludes (⟨.sosa, "isActedOnBy"⟩) (⟨.sosa, "ActuatableProperty"⟩),
    .rangeIncludes (⟨.sosa, "isActedOnBy"⟩) (⟨.sosa, "Actuation"⟩),
    .inverseOf (⟨.sosa, "isActedOnBy"⟩) (⟨.sosa, "actsOnProperty"⟩),
    -- §4.5.2.4 sosa:Sampling
    .decl .cls (⟨.sosa, "Sampling"⟩),
    .annot (⟨.sosa, "Sampling"⟩) (⟨.rdfs, "label"⟩) "Sampling",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "definition"⟩) "An act of Sampling carries out a sampling Procedure to create or transform one or more samples.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Crushing a rock sample in a ball mill.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Digging a pit through a soil sequence.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Dividing a field site into quadrants.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Drawing blood from a patient.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Drilling an observation well.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Establishing a station for environmental monitoring.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Registering an image of the landscape.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Sieving a powder to separate the subset finer than 100-mesh.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Selecting a subset of a population.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Splitting a piece of drill-core to create two new samples.",
    .annot (⟨.sosa, "Sampling"⟩) (⟨.skos, "example"⟩) "Taking a diamond-drill core from a rock outcrop.",
    -- §4.5.2.6 sosa:madeSampling
    .decl .oprop (⟨.sosa, "madeSampling"⟩),
    .annot (⟨.sosa, "madeSampling"⟩) (⟨.rdfs, "label"⟩) "made sampling",
    .annot (⟨.sosa, "madeSampling"⟩) (⟨.skos, "definition"⟩) "Relation between a Sampler (sampling device or entity) and the Sampling act it performed.",
    .domainIncludes (⟨.sosa, "madeSampling"⟩) (⟨.sosa, "Sampler"⟩),
    .rangeIncludes (⟨.sosa, "madeSampling"⟩) (⟨.sosa, "Sampling"⟩),
    .inverseOf (⟨.sosa, "madeSampling"⟩) (⟨.sosa, "madeBySampler"⟩),
    -- §4.5.2.7 sosa:madeBySampler
    .decl .oprop (⟨.sosa, "madeBySampler"⟩),
    .annot (⟨.sosa, "madeBySampler"⟩) (⟨.rdfs, "label"⟩) "made by sampler",
    .annot (⟨.sosa, "madeBySampler"⟩) (⟨.skos, "definition"⟩) "Relation linking an act of Sampling to the Sampler (sampling device or entity) that made it.",
    .domainIncludes (⟨.sosa, "madeBySampler"⟩) (⟨.sosa, "Sampling"⟩),
    .rangeIncludes (⟨.sosa, "madeBySampler"⟩) (⟨.sosa, "Sampler"⟩),
    .inverseOf (⟨.sosa, "madeBySampler"⟩) (⟨.sosa, "madeSampling"⟩),
    -- §4.7.2.1 sosa:Result
    .decl .cls (⟨.sosa, "Result"⟩),
    .annot (⟨.sosa, "Result"⟩) (⟨.rdfs, "label"⟩) "Result",
    .annot (⟨.sosa, "Result"⟩) (⟨.skos, "definition"⟩) "The Result of an Observation, Actuation, or act of Sampling. To store an observation's simple result value one can use the hasSimpleResult property.",
    .annot (⟨.sosa, "Result"⟩) (⟨.skos, "example"⟩) "The value 20 as the height of a certain tree together with the unit, e.g., Meter.",
    -- §4.7.2.2 sosa:hasResult
    .decl .oprop (⟨.sosa, "hasResult"⟩),
    .annot (⟨.sosa, "hasResult"⟩) (⟨.rdfs, "label"⟩) "has result",
    .annot (⟨.sosa, "hasResult"⟩) (⟨.skos, "definition"⟩) "Relation linking an Observation or Actuation or act of Sampling and a Result or Sample.",
    .domainIncludes (⟨.sosa, "hasResult"⟩) (⟨.sosa, "Actuation"⟩),
    .domainIncludes (⟨.sosa, "hasResult"⟩) (⟨.sosa, "Observation"⟩),
    .domainIncludes (⟨.sosa, "hasResult"⟩) (⟨.sosa, "Sampling"⟩),
    .rangeIncludes (⟨.sosa, "hasResult"⟩) (⟨.sosa, "Result"⟩),
    .rangeIncludes (⟨.sosa, "hasResult"⟩) (⟨.sosa, "Sample"⟩),
    .inverseOf (⟨.sosa, "hasResult"⟩) (⟨.sosa, "isResultOf"⟩),
    -- §4.7.2.3 sosa:isResultOf
    .decl .oprop (⟨.sosa, "isResultOf"⟩),
    .annot (⟨.sosa, "isResultOf"⟩) (⟨.rdfs, "label"⟩) "is result of",
    .annot (⟨.sosa, "isResultOf"⟩) (⟨.skos, "definition"⟩) "Relation linking a Result to the Observation or Actuation or act of Sampling that created or caused it.",
    .domainIncludes (⟨.sosa, "isResultOf"⟩) (⟨.sosa, "Result"⟩),
    .domainIncludes (⟨.sosa, "isResultOf"⟩) (⟨.sosa, "Sample"⟩),
    .rangeIncludes (⟨.sosa, "isResultOf"⟩) (⟨.sosa, "Actuation"⟩),
    .rangeIncludes (⟨.sosa, "isResultOf"⟩) (⟨.sosa, "Observation"⟩),
    .rangeIncludes (⟨.sosa, "isResultOf"⟩) (⟨.sosa, "Sampling"⟩),
    .inverseOf (⟨.sosa, "isResultOf"⟩) (⟨.sosa, "hasResult"⟩),
    -- §4.7.2.4 sosa:hasSimpleResult
    .decl .dprop (⟨.sosa, "hasSimpleResult"⟩),
    .annot (⟨.sosa, "hasSimpleResult"⟩) (⟨.rdfs, "label"⟩) "has simple result",
    .annot (⟨.sosa, "hasSimpleResult"⟩) (⟨.skos, "definition"⟩) "The simple value of an Observation or Actuation or act of Sampling.",
    .annot (⟨.sosa, "hasSimpleResult"⟩) (⟨.skos, "example"⟩) "For instance, the values 23 or true.",
    .domainIncludes (⟨.sosa, "hasSimpleResult"⟩) (⟨.sosa, "Actuation"⟩),
    .domainIncludes (⟨.sosa, "hasSimpleResult"⟩) (⟨.sosa, "Observation"⟩),
    .domainIncludes (⟨.sosa, "hasSimpleResult"⟩) (⟨.sosa, "Sampling"⟩),
    -- §4.7.2.5 sosa:resultTime
    .decl .dprop (⟨.sosa, "resultTime"⟩),
    .annot (⟨.sosa, "resultTime"⟩) (⟨.rdfs, "label"⟩) "result time",
    .annot (⟨.sosa, "resultTime"⟩) (⟨.skos, "definition"⟩) "The result time is the instant of time when the Observation, Actuation or Sampling activity was completed.",
    .domainIncludes (⟨.sosa, "resultTime"⟩) (⟨.sosa, "Actuation"⟩),
    .domainIncludes (⟨.sosa, "resultTime"⟩) (⟨.sosa, "Observation"⟩),
    .domainIncludes (⟨.sosa, "resultTime"⟩) (⟨.sosa, "Sampling"⟩),
    .dataRange (⟨.sosa, "resultTime"⟩) (⟨.xsd, "dateTime"⟩),
    -- §4.3.2.4 sosa:phenomenonTime
    .decl .oprop (⟨.sosa, "phenomenonTime"⟩),
    .annot (⟨.sosa, "phenomenonTime"⟩) (⟨.rdfs, "label"⟩) "phenomenon time",
    .annot (⟨.sosa, "phenomenonTime"⟩) (⟨.skos, "definition"⟩) "The time that the Result of an Observation, Actuation or Sampling applies to the FeatureOfInterest. Not necessarily the same as the resultTime. May be an Interval or an Instant, or some other compound TemporalEntity.",
    .domainIncludes (⟨.sosa, "phenomenonTime"⟩) (⟨.sosa, "Actuation"⟩),
    .domainIncludes (⟨.sosa, "phenomenonTime"⟩) (⟨.sosa, "Observation"⟩),
    .domainIncludes (⟨.sosa, "phenomenonTime"⟩) (⟨.sosa, "Sampling"⟩),
    .rangeIncludes (⟨.sosa, "phenomenonTime"⟩) (⟨.time, "TemporalEntity"⟩)
  ]

/-- The ontology `http://www.w3.org/ns/ssn/` (module file `ssn.ttl`). -/
def ssnOnto : Onto where
  iri := "http://www.w3.org/ns/ssn/"
  imports := ["http://www.w3.org/ns/sosa/"]
  axioms := [
    -- ontology header / external declarations
    .decl .cls (⟨.voaf, "Vocabulary"⟩),
    .decl .cls (⟨.foaf, "Agent"⟩),
    .decl .aprop (⟨.foaf, "name"⟩),
    .decl .aprop (⟨.dcterms, "title"⟩),
    .decl .aprop (⟨.dcterms, "description"⟩),
    .decl .aprop (⟨.dcterms, "rights"⟩),
    .decl .aprop (⟨.dcterms, "license"⟩),
    .decl .aprop (⟨.dcterms, "created"⟩),
    .decl .aprop (⟨.dcterms, "creator"⟩),
    .decl .aprop (⟨.skos, "definition"⟩),
    .decl .aprop (⟨.skos, "example"⟩),
    .decl .aprop (⟨.vann, "preferredNamespacePrefix"⟩),
    .decl .aprop (⟨.vann, "preferredNamespaceUri"⟩),
    -- ssn:
    .decl .onto (⟨.ssn, ""⟩),
    .annot (⟨.ssn, ""⟩) (⟨.dcterms, "title"⟩) "Semantic Sensor Network Ontology",
    .annot (⟨.ssn, ""⟩) (⟨.dcterms, "description"⟩) "This ontology describes sensors, actuators and observations, and related concepts. It does not describe domain concepts, time, locations, etc. these are intended to be included from other ontologies via OWL imports.",
    .annot (⟨.ssn, ""⟩) (⟨.dcterms, "creator"⟩) "W3C/OGC Spatial Data on the Web Working Group",
    .annot (⟨.ssn, ""⟩) (⟨.dcterms, "rights"⟩) "Copyright 2017 W3C/OGC.",
    .annot (⟨.ssn, ""⟩) (⟨.dcterms, "license"⟩) "http://www.w3.org/Consortium/Legal/2015/copyright-software-and-document",
    .annot (⟨.ssn, ""⟩) (⟨.dcterms, "license"⟩) "http://www.opengeospatial.org/ogc/Software",
    .annot (⟨.ssn, ""⟩) (⟨.owl, "versionInfo"⟩) "New modular version of the SSN ontology. \n\nThis ontology was originally developed in 2009-2011 by the W3C Semantic Sensor Networks Incubator Group (SSN-XG). For more information on the group's activities see: http://www.w3.org/2005/Incubator/ssn/. The ontology was revised and modularized in 2015-2017 by the W3C/OGC Spatial Data on the Web Working Group, see: https://www.w3.org/2015/spatial/wiki/Semantic_Sensor_Network_Ontology. \n\nIn particular, (a) the scope is extended to include actuation and sampling; (b) the core concepts and properties are factored out into the SOSA ontology. The SSN ontology imports SOSA and adds formal axiomatization consistent with the text definitions in SOSA, and adds classes and properties to accommodate the scope of the original SSN ontology. ",
    .annot (⟨.ssn, ""⟩) (⟨.rdfs, "comment"⟩) "Please report any errors to the W3C Spatial Data on the Web Working Group via the SDW WG Public List public-sdw-wg@w3.org",
    .annot (⟨.ssn, ""⟩) (⟨.rdfs, "seeAlso"⟩) "https://www.w3.org/2015/spatial/wiki/Semantic_Sensor_Network_Ontology",
    .annot (⟨.ssn, ""⟩) (⟨.dcterms, "created"⟩) "2017-04-17",
    .annot (⟨.ssn, ""⟩) (⟨.vann, "preferredNamespacePrefix"⟩) "ssn",
    .annot (⟨.ssn, ""⟩) (⟨.vann, "preferredNamespaceUri"⟩) "http://www.w3.org/ns/ssn/",
    -- §4.6.2.1 sosa:FeatureOfInterest
    .subClass (ca (⟨.sosa, "FeatureOfInterest"⟩)) (.minC 1 (rn (⟨.ssn, "hasProperty"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "FeatureOfInterest"⟩)) (.allV (rn (⟨.ssn, "hasProperty"⟩)) (ca (⟨.ssn, "Property"⟩))),
    .subClass (ca (⟨.sosa, "FeatureOfInterest"⟩)) (.allV (rn (⟨.sosa, "hasSample"⟩)) (ca (⟨.sosa, "Sample"⟩))),
    -- §4.6.2.4 ssn:Property
    .decl .cls (⟨.ssn, "Property"⟩),
    .annot (⟨.ssn, "Property"⟩) (⟨.rdfs, "label"⟩) "Property",
    .annot (⟨.ssn, "Property"⟩) (⟨.skos, "definition"⟩) "A quality of an entity. An aspect of an entity that is intrinsic to and cannot exist without the entity.",
    .subClass (ca (⟨.ssn, "Property"⟩)) (.allV (rn (⟨.ssn, "isPropertyOf"⟩)) (ca (⟨.sosa, "FeatureOfInterest"⟩))),
    -- §4.6.2.5 ssn:hasProperty
    .decl .oprop (⟨.ssn, "hasProperty"⟩),
    .annot (⟨.ssn, "hasProperty"⟩) (⟨.rdfs, "label"⟩) "has property",
    .annot (⟨.ssn, "hasProperty"⟩) (⟨.skos, "definition"⟩) "Relation between an entity and a Property of that entity.",
    .inverseOf (⟨.ssn, "hasProperty"⟩) (⟨.ssn, "isPropertyOf"⟩),
    -- §4.6.2.6 ssn:isPropertyOf
    .decl .oprop (⟨.ssn, "isPropertyOf"⟩),
    .annot (⟨.ssn, "isPropertyOf"⟩) (⟨.rdfs, "label"⟩) "is property of",
    .annot (⟨.ssn, "isPropertyOf"⟩) (⟨.skos, "definition"⟩) "Relation between a Property and the entity it belongs to.",
    .inverseOf (⟨.ssn, "isPropertyOf"⟩) (⟨.ssn, "hasProperty"⟩),
    -- §4.3.2.1 sosa:ObservableProperty
    .subClass (ca (⟨.sosa, "ObservableProperty"⟩)) (ca (⟨.ssn, "Property"⟩)),
    .subClass (ca (⟨.sosa, "ObservableProperty"⟩)) (.allV (rn (⟨.sosa, "isObservedBy"⟩)) (ca (⟨.sosa, "Sensor"⟩))),
    .subClass (ca (⟨.sosa, "ObservableProperty"⟩)) (.allV (ri (⟨.sosa, "observedProperty"⟩)) (ca (⟨.sosa, "Observation"⟩))),
    .subClass (ca (⟨.sosa, "ObservableProperty"⟩)) (.allV (ri (⟨.ssn, "isProxyFor"⟩)) (ca (⟨.ssn, "Stimulus"⟩))),
    -- §4.4.2.1 sosa:ActuatableProperty
    .subClass (ca (⟨.sosa, "ActuatableProperty"⟩)) (ca (⟨.ssn, "Property"⟩)),
    .subClass (ca (⟨.sosa, "ActuatableProperty"⟩)) (.allV (rn (⟨.sosa, "isActedOnBy"⟩)) (ca (⟨.sosa, "Actuation"⟩))),
    -- §4.5.2.1 sosa:Sample
    .subClass (ca (⟨.sosa, "Sample"⟩)) (ca (⟨.sosa, "FeatureOfInterest"⟩)),
    .subClass (ca (⟨.sosa, "Sample"⟩)) (ca (⟨.sosa, "Result"⟩)),
    .subClass (ca (⟨.sosa, "Sample"⟩)) (.minC 1 (rn (⟨.sosa, "isResultOf"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Sample"⟩)) (.allV (rn (⟨.sosa, "isSampleOf"⟩)) (ca (⟨.sosa, "FeatureOfInterest"⟩))),
    .subClass (ca (⟨.sosa, "Sample"⟩)) (.minC 1 (rn (⟨.sosa, "isSampleOf"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Sample"⟩)) (.allV (rn (⟨.sosa, "isResultOf"⟩)) (ca (⟨.sosa, "Sampling"⟩))),
    -- §4.5.2.2 sosa:hasSample
    .invFunctional (rn (⟨.sosa, "hasSample"⟩)),
    -- §4.5.2.3 sosa:isSampleOf
    .functional (rn (⟨.sosa, "isSampleOf"⟩)),
    -- §4.9.2.1 sosa:Platform
    .subClass (ca (⟨.sosa, "Platform"⟩)) (.allV (rn (⟨.sosa, "hosts"⟩)) (ca (⟨.ssn, "System"⟩))),
    .subClass (ca (⟨.sosa, "Platform"⟩)) (.allV (rn (⟨.ssn, "inDeployment"⟩)) (ca (⟨.ssn, "Deployment"⟩))),
    -- §4.9.2.2 sosa:hosts
    .chain [rn (⟨.ssn, "inDeployment"⟩), rn (⟨.ssn, "deployedSystem"⟩)] (rn (⟨.sosa, "hosts"⟩)),
    -- §4.8.2.1 sosa:Procedure
    .subClass (ca (⟨.sosa, "Procedure"⟩)) (.allV (rn (⟨.ssn, "hasInput"⟩)) (ca (⟨.ssn, "Input"⟩))),
    .subClass (ca (⟨.sosa, "Procedure"⟩)) (.allV (rn (⟨.ssn, "hasOutput"⟩)) (ca (⟨.ssn, "Output"⟩))),
    .subClass (ca (⟨.sosa, "Procedure"⟩)) (.allV (rn (⟨.ssn, "implementedBy"⟩)) (ca (⟨.ssn, "System"⟩))),
    -- §4.8.2.5 ssn:hasInput
    .decl .oprop (⟨.ssn, "hasInput"⟩),
    .annot (⟨.ssn, "hasInput"⟩) (⟨.rdfs, "label"⟩) "has input",
    .annot (⟨.ssn, "hasInput"⟩) (⟨.skos, "definition"⟩) "Relation between a Procedure and an Input to it.",
    -- §4.8.2.6 ssn:Input
    .decl .cls (⟨.ssn, "Input"⟩),
    .annot (⟨.ssn, "Input"⟩) (⟨.rdfs, "label"⟩) "Input",
    .annot (⟨.ssn, "Input"⟩) (⟨.skos, "definition"⟩) "Any information that is provided to a Procedure for its use.",
    .subClass (ca (⟨.ssn, "Input"⟩)) (.minC 1 (ri (⟨.ssn, "hasInput"⟩)) (.top)),
    .subClass (ca (⟨.ssn, "Input"⟩)) (.allV (ri (⟨.ssn, "hasInput"⟩)) (ca (⟨.sosa, "Procedure"⟩))),
    -- §4.8.2.7 ssn:hasOutput
    .decl .oprop (⟨.ssn, "hasOutput"⟩),
    .annot (⟨.ssn, "hasOutput"⟩) (⟨.rdfs, "label"⟩) "has output",
    .annot (⟨.ssn, "hasOutput"⟩) (⟨.skos, "definition"⟩) "Relation between a Procedure and an Output of it.",
    -- §4.8.2.8 ssn:Output
    .decl .cls (⟨.ssn, "Output"⟩),
    .annot (⟨.ssn, "Output"⟩) (⟨.rdfs, "label"⟩) "Output",
    .annot (⟨.ssn, "Output"⟩) (⟨.skos, "definition"⟩) "Any information that is reported from a Procedure.",
    .subClass (ca (⟨.ssn, "Output"⟩)) (.minC 1 (ri (⟨.ssn, "hasOutput"⟩)) (.top)),
    .subClass (ca (⟨.ssn, "Output"⟩)) (.allV (ri (⟨.ssn, "hasOutput"⟩)) (ca (⟨.sosa, "Procedure"⟩))),
    -- §4.8.2.3 ssn:implements
    .decl .oprop (⟨.ssn, "implements"⟩),
    .annot (⟨.ssn, "implements"⟩) (⟨.rdfs, "label"⟩) "implements",
    .annot (⟨.ssn, "implements"⟩) (⟨.skos, "definition"⟩) "Relation between an entity that implements a Procedure in some executable way and the Procedure (an algorithm, procedure or method).",
    .annot (⟨.ssn, "implements"⟩) (⟨.skos, "example"⟩) "For example, the relationship between a sensor and the scientific measuring Procedure via which it senses.",
    .inverseOf (⟨.ssn, "implements"⟩) (⟨.ssn, "implementedBy"⟩),
    -- §4.8.2.4 ssn:implementedBy
    .decl .oprop (⟨.ssn, "implementedBy"⟩),
    .annot (⟨.ssn, "implementedBy"⟩) (⟨.rdfs, "label"⟩) "implemented by",
    .annot (⟨.ssn, "implementedBy"⟩) (⟨.skos, "definition"⟩) "Relation between a Procedure (an algorithm, procedure or method) and an entity that implements that Procedure in some executable way.",
    .annot (⟨.ssn, "implementedBy"⟩) (⟨.skos, "example"⟩) "For example, the relationship between a scientific measuring Procedure and a sensor that senses via that Procedure.",
    .inverseOf (⟨.ssn, "implementedBy"⟩) (⟨.ssn, "implements"⟩),
    -- §4.3.2.5 sosa:Sensor
    .subClass (ca (⟨.sosa, "Sensor"⟩)) (ca (⟨.ssn, "System"⟩)),
    .subClass (ca (⟨.sosa, "Sensor"⟩)) (.minC 1 (rn (⟨.ssn, "implements"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Sensor"⟩)) (.allV (rn (⟨.sosa, "observes"⟩)) (ca (⟨.sosa, "ObservableProperty"⟩))),
    .subClass (ca (⟨.sosa, "Sensor"⟩)) (.allV (rn (⟨.sosa, "madeObservation"⟩)) (ca (⟨.sosa, "Observation"⟩))),
    .subClass (ca (⟨.sosa, "Sensor"⟩)) (.allV (rn (⟨.ssn, "detects"⟩)) (ca (⟨.ssn, "Stimulus"⟩))),
    -- §4.3.2.6 sosa:observes
    .subRole (rn (⟨.sosa, "observes"⟩)) (rn (⟨.ssn, "forProperty"⟩)),
    -- §4.4.2.5 sosa:Actuator
    .subClass (ca (⟨.sosa, "Actuator"⟩)) (ca (⟨.ssn, "System"⟩)),
    .subClass (ca (⟨.sosa, "Actuator"⟩)) (.minC 1 (rn (⟨.ssn, "implements"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Actuator"⟩)) (.allV (rn (⟨.ssn, "forProperty"⟩)) (ca (⟨.sosa, "ActuatableProperty"⟩))),
    .subClass (ca (⟨.sosa, "Actuator"⟩)) (.allV (rn (⟨.sosa, "madeActuation"⟩)) (ca (⟨.sosa, "Actuation"⟩))),
    -- §4.5.2.5 sosa:Sampler
    .subClass (ca (⟨.sosa, "Sampler"⟩)) (ca (⟨.ssn, "System"⟩)),
    .subClass (ca (⟨.sosa, "Sampler"⟩)) (.minC 1 (rn (⟨.ssn, "implements"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Sampler"⟩)) (.allV (rn (⟨.sosa, "madeSampling"⟩)) (ca (⟨.sosa, "Sampling"⟩))),
    -- §4.8.2.2 sosa:usedProcedure
    .chain [rn (⟨.sosa, "madeBySensor"⟩), rn (⟨.ssn, "implements"⟩)] (rn (⟨.sosa, "usedProcedure"⟩)),
    .chain [rn (⟨.sosa, "madeByActuator"⟩), rn (⟨.ssn, "implements"⟩)] (rn (⟨.sosa, "usedProcedure"⟩)),
    .chain [rn (⟨.sosa, "madeBySampler"⟩), rn (⟨.ssn, "implements"⟩)] (rn (⟨.sosa, "usedProcedure"⟩)),
    -- §4.3.2.2 sosa:Observation
    .decl .cls (⟨.sosa, "Observation"⟩),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.exactC 1 (rn (⟨.sosa, "madeBySensor"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.allV (rn (⟨.sosa, "madeBySensor"⟩)) (ca (⟨.sosa, "Sensor"⟩))),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.allV (rn (⟨.sosa, "usedProcedure"⟩)) (ca (⟨.sosa, "Procedure"⟩))),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.exactC 1 (rn (⟨.sosa, "hasFeatureOfInterest"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.allV (rn (⟨.sosa, "hasFeatureOfInterest"⟩)) (ca (⟨.sosa, "FeatureOfInterest"⟩))),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.exactC 1 (rn (⟨.sosa, "observedProperty"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.allV (rn (⟨.sosa, "observedProperty"⟩)) (ca (⟨.sosa, "ObservableProperty"⟩))),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.exactC 1 (rn (⟨.ssn, "wasOriginatedBy"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.allV (rn (⟨.ssn, "wasOriginatedBy"⟩)) (ca (⟨.ssn, "Stimulus"⟩))),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.exactC 1 (rn (⟨.sosa, "phenomenonTime"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.minC 1 (rn (⟨.sosa, "hasResult"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.allV (rn (⟨.sosa, "hasResult"⟩)) (ca (⟨.sosa, "Result"⟩))),
    .subClass (ca (⟨.sosa, "Observation"⟩)) (.dexactC 1 (⟨.sosa, "resultTime"⟩)),
    -- §4.4.2.2 sosa:Actuation
    .decl .cls (⟨.sosa, "Actuation"⟩),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.exactC 1 (rn (⟨.sosa, "madeByActuator"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.allV (rn (⟨.sosa, "madeByActuator"⟩)) (ca (⟨.sosa, "Actuator"⟩))),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.allV (rn (⟨.sosa, "usedProcedure"⟩)) (ca (⟨.sosa, "Procedure"⟩))),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.exactC 1 (rn (⟨.sosa, "hasFeatureOfInterest"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.allV (rn (⟨.sosa, "hasFeatureOfInterest"⟩)) (ca (⟨.sosa, "FeatureOfInterest"⟩))),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.minC 1 (rn (⟨.sosa, "actsOnProperty"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.allV (rn (⟨.sosa, "actsOnProperty"⟩)) (ca (⟨.sosa, "ActuatableProperty"⟩))),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.minC 1 (rn (⟨.sosa, "hasResult"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.allV (rn (⟨.sosa, "hasResult"⟩)) (ca (⟨.sosa, "Result"⟩))),
    .subClass (ca (⟨.sosa, "Actuation"⟩)) (.dexactC 1 (⟨.sosa, "resultTime"⟩)),
    -- §4.5.2.4 sosa:Sampling
    .decl .cls (⟨.sosa, "Sampling"⟩),
    .subClass (ca (⟨.sosa, "Sampling"⟩)) (.exactC 1 (rn (⟨.sosa, "madeBySampler"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Sampling"⟩)) (.allV (rn (⟨.sosa, "madeBySampler"⟩)) (ca (⟨.sosa, "Sampler"⟩))),
    .subClass (ca (⟨.sosa, "Sampling"⟩)) (.allV (rn (⟨.sosa, "usedProcedure"⟩)) (ca (⟨.sosa, "Procedure"⟩))),
    .subClass (ca (⟨.sosa, "Sampling"⟩)) (.exactC 1 (rn (⟨.sosa, "hasFeatureOfInterest"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Sampling"⟩)) (.allV (rn (⟨.sosa, "hasFeatureOfInterest"⟩)) (ca (⟨.sosa, "FeatureOfInterest"⟩))),
    .subClass (ca (⟨.sosa, "Sampling"⟩)) (.minC 1 (rn (⟨.sosa, "hasResult"⟩)) (.top)),
    .subClass (ca (⟨.sosa, "Sampling"⟩)) (.allV (rn (⟨.sosa, "hasResult"⟩)) (ca (⟨.sosa, "Sample"⟩))),
    .subClass (ca (⟨.sosa, "Sampling"⟩)) (.dexactC 1 (⟨.sosa, "resultTime"⟩)),
    -- §4.3.2.10 ssn:Stimulus
    .decl .cls (⟨.ssn, "Stimulus"⟩),
    .annot (⟨.ssn, "Stimulus"⟩) (⟨.rdfs, "label"⟩) "Stimulus",
    .annot (⟨.ssn, "Stimulus"⟩) (⟨.skos, "definition"⟩) "An event in the real world that 'triggers' the Sensor. The properties associated to the Stimulus may be different to the eventual observed ObservableProperty. It is the event, not the object, that triggers the Sensor.",
    .subClass (ca (⟨.ssn, "Stimulus"⟩)) (.allV (ri (⟨.ssn, "wasOriginatedBy"⟩)) (ca (⟨.sosa, "Observation"⟩))),
    .subClass (ca (⟨.ssn, "Stimulus"⟩)) (.allV (ri (⟨.ssn, "detects"⟩)) (ca (⟨.sosa, "Sensor"⟩))),
    .subClass (ca (⟨.ssn, "Stimulus"⟩)) (.allV (rn (⟨.ssn, "isProxyFor"⟩)) (ca (⟨.sosa, "ObservableProperty"⟩))),
    -- §4.3.2.12 ssn:wasOriginatedBy
    .decl .oprop (⟨.ssn, "wasOriginatedBy"⟩),
    .functional (rn (⟨.ssn, "wasOriginatedBy"⟩)),
    .annot (⟨.ssn, "wasOriginatedBy"⟩) (⟨.rdfs, "label"⟩) "was originated by",
    .annot (⟨.ssn, "wasOriginatedBy"⟩) (⟨.skos, "definition"⟩) "Relation between an Observation and the Stimulus that originated it.",
    -- §4.3.2.13 ssn:detects
    .decl .oprop (⟨.ssn, "detects"⟩),
    .annot (⟨.ssn, "detects"⟩) (⟨.rdfs, "label"⟩) "detects",
    .annot (⟨.ssn, "detects"⟩) (⟨.skos, "definition"⟩) "A relation from a Sensor to the Stimulus that the Sensor detects. The Stimulus itself will be serving as a proxy for some ObservableProperty.",
    -- §4.3.2.11 ssn:isProxyFor
    .decl .oprop (⟨.ssn, "isProxyFor"⟩),
    .annot (⟨.ssn, "isProxyFor"⟩) (⟨.rdfs, "label"⟩) "is proxy for",
    .annot (⟨.ssn, "isProxyFor"⟩) (⟨.skos, "definition"⟩) "A relation from a Stimulus to the Property that the Stimulus is serving as a proxy for.",
    .annot (⟨.ssn, "isProxyFor"⟩) (⟨.skos, "example"⟩) "For example, the expansion of quicksilver is a stimulus that serves as a proxy for some temperature property. An increase or decrease in the velocity of spinning cups on a wind sensor is serving as a proxy for the wind speed.",
    -- §4.7.2.1 sosa:Result
    .subClass (ca (⟨.sosa, "Result"⟩)) (.minC 1 (rn (⟨.sosa, "isResultOf"⟩)) (.top)),
    -- §4.9.2.4 ssn:System
    .decl .cls (⟨.ssn, "System"⟩),
    .annot (⟨.ssn, "System"⟩) (⟨.rdfs, "label"⟩) "System",
    .annot (⟨.ssn, "System"⟩) (⟨.skos, "definition"⟩) "System is a unit of abstraction for pieces of infrastructure that implement Procedures. A System may have components, its subsystems, which are other systems.",
    .subClass (ca (⟨.ssn, "System"⟩)) (.allV (rn (⟨.sosa, "isHostedBy"⟩)) (ca (⟨.sosa, "Platform"⟩))),
    .subClass (ca (⟨.ssn, "System"⟩)) (.allV (rn (⟨.ssn, "implements"⟩)) (ca (⟨.sosa, "Procedure"⟩))),
    .subClass (ca (⟨.ssn, "System"⟩)) (.allV (rn (⟨.ssn, "hasSubSystem"⟩)) (ca (⟨.ssn, "System"⟩))),
    .subClass (ca (⟨.ssn, "System"⟩)) (.allV (ri (⟨.ssn, "hasSubSystem"⟩)) (ca (⟨.ssn, "System"⟩))),
    .subClass (ca (⟨.ssn, "System"⟩)) (.allV (rn (⟨.ssn, "hasDeployment"⟩)) (ca (⟨.ssn, "Deployment"⟩))),
    -- §4.9.2.5 ssn:hasSubSystem
    .decl .oprop (⟨.ssn, "hasSubSystem"⟩),
    .annot (⟨.ssn, "hasSubSystem"⟩) (⟨.rdfs, "label"⟩) "has subsystem",
    .annot (⟨.ssn, "hasSubSystem"⟩) (⟨.skos, "definition"⟩) "Relation between a System and its component parts.",
    -- §4.9.2.6 ssn:Deployment
    .decl .cls (⟨.ssn, "Deployment"⟩),
    .annot (⟨.ssn, "Deployment"⟩) (⟨.rdfs, "label"⟩) "Deployment",
    .annot (⟨.ssn, "Deployment"⟩) (⟨.skos, "definition"⟩) "Describes the Deployment of one or more Systems for a particular purpose. Deployment may be done on a Platform.",
    .annot (⟨.ssn, "Deployment"⟩) (⟨.skos, "example"⟩) "For example, a temperature Sensor deployed on a wall, or a whole network of Sensors deployed for an Observation campaign.",
    .subClass (ca (⟨.ssn, "Deployment"⟩)) (.allV (rn (⟨.ssn, "deployedSystem"⟩)) (ca (⟨.ssn, "System"⟩))),
    .subClass (ca (⟨.ssn, "Deployment"⟩)) (.allV (rn (⟨.ssn, "deployedOnPlatform"⟩)) (ca (⟨.sosa, "Platform"⟩))),
    .subClass (ca (⟨.ssn, "Deployment"⟩)) (.allV (rn (⟨.ssn, "forProperty"⟩)) (ca (⟨.ssn, "Property"⟩))),
    -- §4.9.2.7 ssn:deployedSystem
    .decl .oprop (⟨.ssn, "deployedSystem"⟩),
    .annot (⟨.ssn, "deployedSystem"⟩) (⟨.rdfs, "label"⟩) "deployed system",
    .annot (⟨.ssn, "deployedSystem"⟩) (⟨.skos, "definition"⟩) "Relation between a Deployment and a deployed System.",
    .inverseOf (⟨.ssn, "deployedSystem"⟩) (⟨.ssn, "hasDeployment"⟩),
    -- §4.9.2.8 ssn:hasDeployment
    .decl .oprop (⟨.ssn, "hasDeployment"⟩),
    .annot (⟨.ssn, "hasDeployment"⟩) (⟨.rdfs, "label"⟩) "has deployment",
    .annot (⟨.ssn, "hasDeployment"⟩) (⟨.skos, "definition"⟩) "Relation between a System and a Deployment, recording that the System is deployed in that Deployment.",
    .inverseOf (⟨.ssn, "hasDeployment"⟩) (⟨.ssn, "deployedSystem"⟩),
    -- §4.9.2.9 ssn:deployedOnPlatform
    .decl .oprop (⟨.ssn, "deployedOnPlatform"⟩),
    .annot (⟨.ssn, "deployedOnPlatform"⟩) (⟨.rdfs, "label"⟩) "deployed on platform",
    .annot (⟨.ssn, "deployedOnPlatform"⟩) (⟨.skos, "definition"⟩) "Relation between a Deployment and the Platform on which the Systems are deployed.",
    .inverseOf (⟨.ssn, "deployedOnPlatform"⟩) (⟨.ssn, "inDeployment"⟩),
    -- §4.9.2.10 ssn:inDeployment
    .decl .oprop (⟨.ssn, "inDeployment"⟩),
    .annot (⟨.ssn, "inDeployment"⟩) (⟨.rdfs, "label"⟩) "in deployment",
    .annot (⟨.ssn, "inDeployment"⟩) (⟨.skos, "definition"⟩) "Relation between a Platform and a Deployment, meaning that the deployedSystems of the Deployment are hosted on the Platform.",
    .annot (⟨.ssn, "inDeployment"⟩) (⟨.skos, "example"⟩) "For example, a relation between a buoy and a deployment of several Sensors.",
    .inverseOf (⟨.ssn, "inDeployment"⟩) (⟨.ssn, "deployedOnPlatform"⟩),
    -- §4.6.2.7 ssn:forProperty
    .decl .oprop (⟨.ssn, "forProperty"⟩),
    .annot (⟨.ssn, "forProperty"⟩) (⟨.rdfs, "label"⟩) "for property",
    .annot (⟨.ssn, "forProperty"⟩) (⟨.skos, "definition"⟩) "A relation between some aspect of an entity and a Property.",
    .annot (⟨.ssn, "forProperty"⟩) (⟨.skos, "example"⟩) "For example, from a Sensor to the properties it can observe; from an Actuator to the properties it can act on; from a Deployment to the properties it was installed to observe or act on; from a SystemCapability to the Property the capability is described for."
  ]

/-- The ontology `http://www.w3.org/ns/ssn/systems/` (module file `ssn-system.ttl`). -/
def ssnSystemOnto : Onto where
  iri := "http://www.w3.org/ns/ssn/systems/"
  imports := ["http://www.w3.org/ns/ssn/"]
  axioms := [
    -- ontology header / external declarations
    .decl .cls (⟨.voaf, "Vocabulary"⟩),
    .decl .cls (⟨.foaf, "Agent"⟩),
    .decl .aprop (⟨.foaf, "name"⟩),
    .decl .aprop (⟨.dcterms, "title"⟩),
    .decl .aprop (⟨.dcterms, "description"⟩),
    .decl .aprop (⟨.dcterms, "rights"⟩),
    .decl .aprop (⟨.dcterms, "license"⟩),
    .decl .aprop (⟨.dcterms, "created"⟩),
    .decl .aprop (⟨.dcterms, "creator"⟩),
    .decl .aprop (⟨.skos, "definition"⟩),
    .decl .aprop (⟨.skos, "example"⟩),
    .decl .aprop (⟨.vann, "preferredNamespacePrefix"⟩),
    .decl .aprop (⟨.vann, "preferredNamespaceUri"⟩),
    -- ssn-system:
    .decl .onto (⟨.ssnSystem, ""⟩),
    .annot (⟨.ssnSystem, ""⟩) (⟨.dcterms, "title"⟩) "System capabilities, operating ranges, and survival ranges ontology",
    .annot (⟨.ssnSystem, ""⟩) (⟨.dcterms, "description"⟩) "This ontology describes system capabilities, operating ranges, and survival ranges.",
    .annot (⟨.ssnSystem, ""⟩) (⟨.dcterms, "creator"⟩) "W3C/OGC Spatial Data on the Web Working Group",
    .annot (⟨.ssnSystem, ""⟩) (⟨.dcterms, "rights"⟩) "Copyright 2017 W3C/OGC.",
    .annot (⟨.ssnSystem, ""⟩) (⟨.dcterms, "license"⟩) "http://www.w3.org/Consortium/Legal/2015/copyright-software-and-document",
    .annot (⟨.ssnSystem, ""⟩) (⟨.dcterms, "license"⟩) "http://www.opengeospatial.org/ogc/Software",
    .annot (⟨.ssnSystem, ""⟩) (⟨.rdfs, "comment"⟩) "Please report any errors to the W3C Spatial Data on the Web Working Group via the SDW WG Public List public-sdw-wg@w3.org",
    .annot (⟨.ssnSystem, ""⟩) (⟨.rdfs, "seeAlso"⟩) "https://www.w3.org/2015/spatial/wiki/Semantic_Sensor_Network_Ontology",
    .annot (⟨.ssnSystem, ""⟩) (⟨.dcterms, "created"⟩) "2017-05-14",
    .annot (⟨.ssnSystem, ""⟩) (⟨.vann, "preferredNamespacePrefix"⟩) "ssn-system",
    .annot (⟨.ssnSystem, ""⟩) (⟨.vann, "preferredNamespaceUri"⟩) "http://www.w3.org/ns/ssn/systems/",
    -- §5.1.2.32 ssn-system:qualityOfObservation
    .decl .oprop (⟨.ssnSystem, "qualityOfObservation"⟩),
    .annot (⟨.ssnSystem, "qualityOfObservation"⟩) (⟨.rdfs, "label"⟩) "quality of observation",
    .annot (⟨.ssnSystem, "qualityOfObservation"⟩) (⟨.skos, "definition"⟩) "Relation linking an Observation to the adjudged quality of the Result. This is complimentary to the SystemCapability information recorded for the Sensor that made the Observation.",
    -- §5.1.2.1 ssn:System
    .subClass (ca (⟨.ssn, "System"⟩)) (.allV (rn (⟨.ssnSystem, "hasSystemCapability"⟩)) (ca (⟨.ssnSystem, "SystemCapability"⟩))),
    .subClass (ca (⟨.ssn, "System"⟩)) (.allV (rn (⟨.ssnSystem, "hasOperatingRange"⟩)) (ca (⟨.ssnSystem, "OperatingRange"⟩))),
    .subClass (ca (⟨.ssn, "System"⟩)) (.allV (rn (⟨.ssnSystem, "hasSurvivalRange"⟩)) (ca (⟨.ssnSystem, "SurvivalRange"⟩))),
    -- §5.1.2.2 ssn-system:inCondition
    .decl .oprop (⟨.ssnSystem, "inCondition"⟩),
    .annot (⟨.ssnSystem, "inCondition"⟩) (⟨.rdfs, "label"⟩) "in condition",
    .annot (⟨.ssnSystem, "inCondition"⟩) (⟨.skos, "definition"⟩) "Describes the prevailing environmental conditions for SystemCapabilites, OperatingRanges and SurvivalRanges.",
    .annot (⟨.ssnSystem, "inCondition"⟩) (⟨.skos, "example"⟩) "Used for example to say that a sensor has a particular accuracy in particular conditions.",
    -- §5.1.2.3 ssn-system:Condition
    .decl .cls (⟨.ssnSystem, "Condition"⟩),
    .annot (⟨.ssnSystem, "Condition"⟩) (⟨.rdfs, "label"⟩) "Condition",
    .annot (⟨.ssnSystem, "Condition"⟩) (⟨.skos, "definition"⟩) "Used to specify ranges for qualities that act as conditions on a system/sensor's operation.  For example, wind speed of 10-60m/s may be used as the condition on a SystemProperty, for example, to state that a sensor has a particular accuracy in that condition.",
    .subClass (ca (⟨.ssnSystem, "Condition"⟩)) (ca (⟨.ssn, "Property"⟩)),
    -- §5.1.2.4 ssn-system:hasSystemCapability
    .decl .oprop (⟨.ssnSystem, "hasSystemCapability"⟩),
    .annot (⟨.ssnSystem, "hasSystemCapability"⟩) (⟨.rdfs, "label"⟩) "has system capability",
    .annot (⟨.ssnSystem, "hasSystemCapability"⟩) (⟨.skos, "definition"⟩) "Relation from a System to a SystemCapability describing the capabilities of the System under certain Conditions.",
    .subRole (rn (⟨.ssnSystem, "hasSystemCapability"⟩)) (rn (⟨.ssn, "hasProperty"⟩)),
    -- §5.1.2.5 ssn-system:SystemCapability
    .decl .cls (⟨.ssnSystem, "SystemCapability"⟩),
    .annot (⟨.ssnSystem, "SystemCapability"⟩) (⟨.rdfs, "label"⟩) "System Capability",
    .annot (⟨.ssnSystem, "SystemCapability"⟩) (⟨.skos, "definition"⟩) "Describes normal measurement, actuation, sampling properties such as accuracy, range, precision, etc. of a System under some specified Conditions such as a temperature range.\n\n    The capabilities specified here are those that affect the primary purpose of the System, while those in OperatingRange represent the system's normal operating environment, including conditions that don't affect the observations or the actuations.",
    .subClass (ca (⟨.ssnSystem, "SystemCapability"⟩)) (ca (⟨.ssn, "Property"⟩)),
    .subClass (ca (⟨.ssnSystem, "SystemCapability"⟩)) (.allV (rn (⟨.ssn, "forProperty"⟩)) (ca (⟨.ssn, "Property"⟩))),
    .subClass (ca (⟨.ssnSystem, "SystemCapability"⟩)) (.allV (rn (⟨.ssnSystem, "hasSystemProperty"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩))),
    .subClass (ca (⟨.ssnSystem, "SystemCapability"⟩)) (.minC 1 (rn (⟨.ssnSystem, "inCondition"⟩)) (.top)),
    .subClass (ca (⟨.ssnSystem, "SystemCapability"⟩)) (.allV (rn (⟨.ssnSystem, "inCondition"⟩)) (ca (⟨.ssnSystem, "Condition"⟩))),
    .subClass (ca (⟨.ssnSystem, "SystemCapability"⟩)) (.allV (ri (⟨.ssnSystem, "hasSystemCapability"⟩)) (ca (⟨.ssn, "System"⟩))),
    -- §5.1.2.6 ssn-system:hasSystemProperty
    .decl .oprop (⟨.ssnSystem, "hasSystemProperty"⟩),
    .annot (⟨.ssnSystem, "hasSystemProperty"⟩) (⟨.rdfs, "label"⟩) "has system property",
    .annot (⟨.ssnSystem, "hasSystemProperty"⟩) (⟨.skos, "definition"⟩) "Relation from an SystemCapability of a System to a SystemProperty describing the capabilities of the System.",
    .subRole (rn (⟨.ssnSystem, "hasSystemProperty"⟩)) (rn (⟨.ssn, "hasProperty"⟩)),
    -- §5.1.2.7 ssn-system:SystemProperty
    .decl .cls (⟨.ssnSystem, "SystemProperty"⟩),
    .annot (⟨.ssnSystem, "SystemProperty"⟩) (⟨.rdfs, "label"⟩) "System Property",
    .annot (⟨.ssnSystem, "SystemProperty"⟩) (⟨.skos, "definition"⟩) "An identifiable and observable characteristic that represents the System's ability to operate its primary purpose: a Sensor to make Observations, an Actuator to make Actuations, or a Sampler to make Samplings.",
    .subClass (ca (⟨.ssnSystem, "SystemProperty"⟩)) (ca (⟨.ssn, "Property"⟩)),
    .subClass (ca (⟨.ssnSystem, "SystemProperty"⟩)) (.minC 1 (ri (⟨.ssnSystem, "hasSystemProperty"⟩)) (.top)),
    .subClass (ca (⟨.ssnSystem, "SystemProperty"⟩)) (.allV (ri (⟨.ssnSystem, "hasSystemProperty"⟩)) (ca (⟨.ssnSystem, "SystemCapability"⟩))),
    -- §5.1.2.8 ssn-system:MeasurementRange
    .decl .cls (⟨.ssnSystem, "MeasurementRange"⟩),
    .annot (⟨.ssnSystem, "MeasurementRange"⟩) (⟨.rdfs, "label"⟩) "Measurement Range",
    .annot (⟨.ssnSystem, "MeasurementRange"⟩) (⟨.skos, "definition"⟩) "The set of values that the Sensor can return as the Result of an Observation under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "MeasurementRange"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    .subClass (ca (⟨.ssnSystem, "MeasurementRange"⟩)) (.allV (ri (⟨.ssnSystem, "hasSystemProperty"⟩)) (.allV (ri (⟨.ssnSystem, "hasSystemCapability"⟩)) (ca (⟨.sosa, "Sensor"⟩)))),
    -- §5.1.2.9 ssn-system:ActuationRange
    .decl .cls (⟨.ssnSystem, "ActuationRange"⟩),
    .annot (⟨.ssnSystem, "ActuationRange"⟩) (⟨.rdfs, "label"⟩) "Actuation Range",
    .annot (⟨.ssnSystem, "ActuationRange"⟩) (⟨.skos, "definition"⟩) "The set of values that the Actuator can return as the Result of an Actuation under the defined Conditions with the defined system properties.",
    .subClass (ca (⟨.ssnSystem, "ActuationRange"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    .subClass (ca (⟨.ssnSystem, "ActuationRange"⟩)) (.allV (ri (⟨.ssnSystem, "hasSystemProperty"⟩)) (.allV (ri (⟨.ssnSystem, "hasSystemCapability"⟩)) (ca (⟨.sosa, "Actuator"⟩)))),
    -- §5.1.2.10 ssn-system:Accuracy
    .decl .cls (⟨.ssnSystem, "Accuracy"⟩),
    .annot (⟨.ssnSystem, "Accuracy"⟩) (⟨.rdfs, "label"⟩) "Accuracy",
    .annot (⟨.ssnSystem, "Accuracy"⟩) (⟨.skos, "definition"⟩) "The closeness of agreement between the Result of an Observation (resp. the command of an Actuation) and the true value of the observed ObservableProperty (resp. of the acted on ActuatableProperty) under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "Accuracy"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    -- §5.1.2.11 ssn-system:DetectionLimit
    .decl .cls (⟨.ssnSystem, "DetectionLimit"⟩),
    .annot (⟨.ssnSystem, "DetectionLimit"⟩) (⟨.rdfs, "label"⟩) "Detection Limit",
    .annot (⟨.ssnSystem, "DetectionLimit"⟩) (⟨.skos, "definition"⟩) "An observed value for which the probability of falsely claiming the absence of a component in a material is beta, given a probability alpha of falsely claiming its presence.",
    .subClass (ca (⟨.ssnSystem, "DetectionLimit"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    .subClass (ca (⟨.ssnSystem, "DetectionLimit"⟩)) (.allV (ri (⟨.ssnSystem, "hasSystemProperty"⟩)) (.allV (ri (⟨.ssnSystem, "hasSystemCapability"⟩)) (ca (⟨.sosa, "Sensor"⟩)))),
    -- §5.1.2.12 ssn-system:Drift
    .decl .cls (⟨.ssnSystem, "Drift"⟩),
    .annot (⟨.ssnSystem, "Drift"⟩) (⟨.rdfs, "label"⟩) "Drift",
    .annot (⟨.ssnSystem, "Drift"⟩) (⟨.skos, "definition"⟩) "As a Sensor Property: a continuous or incremental change in the reported values of Observations over time for an unchanging Property under the defined Conditions.\n\n      As an Actuator Property: a continuous or incremental change in the true value of the acted on ActuatableProperty over time for an unchanging command under the defined Conditions.",
    .annot (⟨.ssnSystem, "Drift"⟩) (⟨.rdfs, "comment"⟩) "As a Sensor Property: a continuous or incremental change in the reported values of Observations over time for an unchanging Property under the defined Conditions. \n\n      As an Actuator Property: a continuous or incremental change in the true value of the acted on ActuatableProperty over time for an unchanging command under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "Drift"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    -- §5.1.2.13 ssn-system:Frequency
    .decl .cls (⟨.ssnSystem, "Frequency"⟩),
    .annot (⟨.ssnSystem, "Frequency"⟩) (⟨.rdfs, "label"⟩) "Frequency",
    .annot (⟨.ssnSystem, "Frequency"⟩) (⟨.skos, "definition"⟩) "The smallest possible time between one Observation, Actuation, or Sampling and the next, under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "Frequency"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    -- §5.1.2.14 ssn-system:Latency
    .decl .cls (⟨.ssnSystem, "Latency"⟩),
    .annot (⟨.ssnSystem, "Latency"⟩) (⟨.rdfs, "label"⟩) "Latency",
    .annot (⟨.ssnSystem, "Latency"⟩) (⟨.skos, "definition"⟩) "The time between a command for an Observation (resp. Actuation) and the Sensor providing a Result (resp. the Actuator operating the Actuation), under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "Latency"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    -- §5.1.2.15 ssn-system:Precision
    .decl .cls (⟨.ssnSystem, "Precision"⟩),
    .annot (⟨.ssnSystem, "Precision"⟩) (⟨.rdfs, "label"⟩) "Precision",
    .annot (⟨.ssnSystem, "Precision"⟩) (⟨.skos, "definition"⟩) "As a Sensor Property: the closeness of agreement between replicate Observations on an unchanged or similar Property value: i.e., a measure of a Sensor's ability to consistently reproduce an Observation, under the defined Conditions.\n\n      As an Actuator Property: the closeness of agreement between replicate Actuations for an unchanged or similar command: i.e., a measure of an Actuator's ability to consistently reproduce an Actuation, under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "Precision"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    -- §5.1.2.16 ssn-system:Resolution
    .decl .cls (⟨.ssnSystem, "Resolution"⟩),
    .annot (⟨.ssnSystem, "Resolution"⟩) (⟨.rdfs, "label"⟩) "Resolution",
    .annot (⟨.ssnSystem, "Resolution"⟩) (⟨.skos, "definition"⟩) "As a Sensor Property: the smallest difference in the value of a ObservableProperty being observed that would result in perceptably different values of Observation Results, under the defined Conditions.\n\n      As an Actuator Property: the smallest difference in the value of an Actuation command that would result in a value change of the ActuatableProperty being acted on, under the defined Conditions.",
    .annot (⟨.ssnSystem, "Resolution"⟩) (⟨.rdfs, "comment"⟩) "As a Sensor Property: the smallest difference in the value of a ObservableProperty being observed that would result in perceptably different values of Observation Results, under the defined Conditions. \n\n      As an Actuator Property: the smallest difference in the value of an Actuation command that would result in a value change of the ActuatableProperty being acted on, under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "Resolution"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    -- §5.1.2.17 ssn-system:ResponseTime
    .decl .cls (⟨.ssnSystem, "ResponseTime"⟩),
    .annot (⟨.ssnSystem, "ResponseTime"⟩) (⟨.rdfs, "label"⟩) "Response Time",
    .annot (⟨.ssnSystem, "ResponseTime"⟩) (⟨.skos, "definition"⟩) "As a Sensor Property: the time between a (step) change in the value of an observed ObservableProperty and a Sensor (possibly with specified error) 'settling' on an observed value, under the defined Conditions.\n\n      As an Actuator property: the time between a (step) change in the command of an Actuator and the 'settling' of the value of the acted on ActuatableProperty, under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "ResponseTime"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    -- §5.1.2.18 ssn-system:Selectivity
    .decl .cls (⟨.ssnSystem, "Selectivity"⟩),
    .annot (⟨.ssnSystem, "Selectivity"⟩) (⟨.rdfs, "label"⟩) "Selectivity",
    .annot (⟨.ssnSystem, "Selectivity"⟩) (⟨.skos, "definition"⟩) "As a Sensor Property: Selectivity is a Property of a Sensor whereby it provides observed values for one or more ObservableProperties such that the Results for each ObservableProperty are independent of other Properties in the FeatureOfInterest being investigated,  under the defined Conditions.\n\n      As an Actuator Property: Selectivity is a Property of an Actuator whereby it acts on one or more ActuatableProperties such as the Results for each ActuatableProperty are independent of other Properties in the FeatureOfInterest being acted on, under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "Selectivity"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    -- §5.1.2.19 ssn-system:Sensitivity
    .decl .cls (⟨.ssnSystem, "Sensitivity"⟩),
    .annot (⟨.ssnSystem, "Sensitivity"⟩) (⟨.rdfs, "label"⟩) "Sensitivity",
    .annot (⟨.ssnSystem, "Sensitivity"⟩) (⟨.skos, "definition"⟩) "As a Sensor Property: Sensitivity is the quotient of the change in a Result of Observation and the corresponding change in a value of an ObservableProperty being observed, under the defined Conditions.\n\n       As an Actuator Property: Sensitivity is the quotient of the change in a command of Actuation and the corresponding change in a value of an ActuatableProperty being acted on, under the defined Conditions.",
    .subClass (ca (⟨.ssnSystem, "Sensitivity"⟩)) (ca (⟨.ssnSystem, "SystemProperty"⟩)),
    -- §5.1.2.20 ssn-system:hasOperatingRange
    .decl .oprop (⟨.ssnSystem, "hasOperatingRange"⟩),
    .annot (⟨.ssnSystem, "hasOperatingRange"⟩) (⟨.rdfs, "label"⟩) "has operating range",
    .annot (⟨.ssnSystem, "hasOperatingRange"⟩) (⟨.skos, "definition"⟩) "Relation from a System to an OperatingRange describing the normal operating environment of the System.",
    .subRole (rn (⟨.ssnSystem, "hasOperatingRange"⟩)) (rn (⟨.ssn, "hasProperty"⟩)),
    -- §5.1.2.21 ssn-system:OperatingRange
    .decl .cls (⟨.ssnSystem, "OperatingRange"⟩),
    .annot (⟨.ssnSystem, "OperatingRange"⟩) (⟨.rdfs, "label"⟩) "Operating Range",
    .annot (⟨.ssnSystem, "OperatingRange"⟩) (⟨.skos, "definition"⟩) "Describes normal OperatingProperties of a System under some specified Conditions. For example, to the power requirement or maintenance schedule of a System under a specified temperature range.\n\n    In the absence of OperatingProperties, it simply describes the Conditions in which a System is expected to operate.\n\n    The System continues to operate as defined using SystemCapability. If, however, the SurvivalRange is violated, the System is 'damaged' and SystemCapability specifications may no longer hold.",
    .annot (⟨.ssnSystem, "OperatingRange"⟩) (⟨.rdfs, "comment"⟩) "Describes normal OperatingProperties of a System under some specified Conditions. For example, to the power requirement or maintenance schedule of a System under a specified temperature range.\n\n    In the absence of OperatingProperties, simply describes the Conditions in which a System is expected to operate.\n\n    The System continues to operate as defined using SystemCapability. If, however, the SurvivalRange is violated, the System is 'damaged' and SystemCapability specifications may no longer hold.",
    .subClass (ca (⟨.ssnSystem, "OperatingRange"⟩)) (.minC 1 (rn (⟨.ssnSystem, "inCondition"⟩)) (.top)),
    .subClass (ca (⟨.ssnSystem, "OperatingRange"⟩)) (.allV (rn (⟨.ssnSystem, "inCondition"⟩)) (ca (⟨.ssnSystem, "Condition"⟩))),
    .subClass (ca (⟨.ssnSystem, "OperatingRange"⟩)) (.allV (ri (⟨.ssnSystem, "hasOperatingRange"⟩)) (ca (⟨.ssn, "System"⟩))),
    .subClass (ca (⟨.ssnSystem, "OperatingRange"⟩)) (.allV (rn (⟨.ssnSystem, "hasOperatingProperty"⟩)) (ca (⟨.ssnSystem, "OperatingProperty"⟩))),
    .subClass (ca (⟨.ssnSystem, "OperatingRange"⟩)) (ca (⟨.ssn, "Property"⟩)),
    -- §5.1.2.22 ssn-system:hasOperatingProperty
    .decl .oprop (⟨.ssnSystem, "hasOperatingProperty"⟩),
    .annot (⟨.ssnSystem, "hasOperatingProperty"⟩) (⟨.rdfs, "label"⟩) "has operating property",
    .annot (⟨.ssnSystem, "hasOperatingProperty"⟩) (⟨.skos, "definition"⟩) "Relation from an OperatingRange of a System to a OperatingPropery describing the operating range of the System.",
    .subRole (rn (⟨.ssnSystem, "hasOperatingProperty"⟩)) (rn (⟨.ssn, "hasProperty"⟩)),
    -- §5.1.2.23 ssn-system:OperatingProperty
    .decl .cls (⟨.ssnSystem, "OperatingProperty"⟩),
    .annot (⟨.ssnSystem, "OperatingProperty"⟩) (⟨.rdfs, "label"⟩) "Operating Property",
    .annot (⟨.ssnSystem, "OperatingProperty"⟩) (⟨.skos, "definition"⟩) "An identifiable characteristic that represents how the System operates under the specified Conditions. May describe power ranges, power sources, standard configurations, attachments and the like.",
    .subClass (ca (⟨.ssnSystem, "OperatingProperty"⟩)) (ca (⟨.ssn, "Property"⟩)),
    .subClass (ca (⟨.ssnSystem, "OperatingProperty"⟩)) (.minC 1 (ri (⟨.ssnSystem, "hasOperatingProperty"⟩)) (.top)),
    .subClass (ca (⟨.ssnSystem, "OperatingProperty"⟩)) (.allV (ri (⟨.ssnSystem, "hasOperatingProperty"⟩)) (ca (⟨.ssnSystem, "OperatingRange"⟩))),
    -- §5.1.2.24 ssn-system:MaintenanceSchedule
    .decl .cls (⟨.ssnSystem, "MaintenanceSchedule"⟩),
    .annot (⟨.ssnSystem, "MaintenanceSchedule"⟩) (⟨.rdfs, "label"⟩) "Maintenance Schedule",
    .annot (⟨.ssnSystem, "MaintenanceSchedule"⟩) (⟨.skos, "definition"⟩) "Schedule of maintenance for a System in the specified Conditions.",
    .subClass (ca (⟨.ssnSystem, "MaintenanceSchedule"⟩)) (ca (⟨.ssnSystem, "OperatingProperty"⟩)),
    -- §5.1.2.25 ssn-system:OperatingPowerRange
    .decl .cls (⟨.ssnSystem, "OperatingPowerRange"⟩),
    .annot (⟨.ssnSystem, "OperatingPowerRange"⟩) (⟨.rdfs, "label"⟩) "Operating Power Range",
    .annot (⟨.ssnSystem, "OperatingPowerRange"⟩) (⟨.skos, "definition"⟩) "Power range in which a System is expected to operate in the specified Conditions.",
    .subClass (ca (⟨.ssnSystem, "OperatingPowerRange"⟩)) (ca (⟨.ssnSystem, "OperatingProperty"⟩)),
    -- §5.1.2.26 ssn-system:hasSurvivalRange
    .decl .oprop (⟨.ssnSystem, "hasSurvivalRange"⟩),
    .annot (⟨.ssnSystem, "hasSurvivalRange"⟩) (⟨.rdfs, "label"⟩) "has survival range",
    .annot (⟨.ssnSystem, "hasSurvivalRange"⟩) (⟨.skos, "definition"⟩) "Relation from a System to a SurvivalRange.",
    .subRole (rn (⟨.ssnSystem, "hasSurvivalRange"⟩)) (rn (⟨.ssn, "hasProperty"⟩)),
    -- §5.1.2.27 ssn-system:SurvivalRange
    .decl .cls (⟨.ssnSystem, "SurvivalRange"⟩),
    .annot (⟨.ssnSystem, "SurvivalRange"⟩) (⟨.rdfs, "label"⟩) "Survival Range",
    .annot (⟨.ssnSystem, "SurvivalRange"⟩) (⟨.skos, "definition"⟩) "Describes SurvivalProperties of a System under some specified Conditions. For example, the lifetime of a System under a specified temperature range.\n\n    In the absence of SurvivalProperties, simply describes the Conditions a System can be exposed to without damage. For example, the temperature range a System can withstand before being considered damaged.\n\n    The System continues to operate as defined using SystemCapability. If, however, the SurvivalRange is violated, the System is 'damaged' and SystemCapability specifications may no longer hold.",
    .annot (⟨.ssnSystem, "SurvivalRange"⟩) (⟨.rdfs, "comment"⟩) "Describes survival capabilities of a System under some specified Conditions. For example, to the lifetime of a System under a specified temperature range.\n\n    In the absence of SurvivalProperties, simply describes the Conditions a System can be exposed to without damage. For example, the temperature range a System can withstand before being considered damaged.\n\n    The System continues to operate as defined using SystemCapability. If, however, the OperatingProperty is violated, the System is operating 'out of operating range' and SystemCapability specifications may no longer hold.",
    .subClass (ca (⟨.ssnSystem, "SurvivalRange"⟩)) (ca (⟨.ssn, "Property"⟩)),
    .subClass (ca (⟨.ssnSystem, "SurvivalRange"⟩)) (.minC 1 (rn (⟨.ssnSystem, "inCondition"⟩)) (.top)),
    .subClass (ca (⟨.ssnSystem, "SurvivalRange"⟩)) (.allV (rn (⟨.ssnSystem, "hasSurvivalProperty"⟩)) (ca (⟨.ssnSystem, "SurvivalProperty"⟩))),
    .subClass (ca (⟨.ssnSystem, "SurvivalRange"⟩)) (.allV (rn (⟨.ssnSystem, "inCondition"⟩)) (ca (⟨.ssnSystem, "Condition"⟩))),
    .subClass (ca (⟨.ssnSystem, "SurvivalRange"⟩)) (.allV (ri (⟨.ssnSystem, "hasSurvivalRange"⟩)) (ca (⟨.ssn, "System"⟩))),
    -- §5.1.2.28 ssn-system:hasSurvivalProperty
    .decl .oprop (⟨.ssnSystem, "hasSurvivalProperty"⟩),
    .annot (⟨.ssnSystem, "hasSurvivalProperty"⟩) (⟨.rdfs, "label"⟩) "has survival property",
    .annot (⟨.ssnSystem, "hasSurvivalProperty"⟩) (⟨.skos, "definition"⟩) "Relation from a SurvivalRange of a System to a SurvivalProperty describing the survival range of the System.",
    .subRole (rn (⟨.ssnSystem, "hasSurvivalProperty"⟩)) (rn (⟨.ssn, "hasProperty"⟩)),
    -- §5.1.2.29 ssn-system:SurvivalProperty
    .decl .cls (⟨.ssnSystem, "SurvivalProperty"⟩),
    .annot (⟨.ssnSystem, "SurvivalProperty"⟩) (⟨.rdfs, "label"⟩) "Survival Property",
    .annot (⟨.ssnSystem, "SurvivalProperty"⟩) (⟨.skos, "definition"⟩) "An identifiable characteristic that represents the extent of the System's useful life under the specified Conditions. May describe for example total battery life or number of recharges, or, for Sensors that are used only a fixed number of times, the number of observations that can be made before the sensing capability is depleted.",
    .subClass (ca (⟨.ssnSystem, "SurvivalProperty"⟩)) (ca (⟨.ssn, "Property"⟩)),
    .subClass (ca (⟨.ssnSystem, "SurvivalProperty"⟩)) (.minC 1 (ri (⟨.ssnSystem, "hasSurvivalProperty"⟩)) (.top)),
    .subClass (ca (⟨.ssnSystem, "SurvivalProperty"⟩)) (.allV (ri (⟨.ssnSystem, "hasSurvivalProperty"⟩)) (ca (⟨.ssnSystem, "SurvivalRange"⟩))),
    -- §5.1.2.30 ssn-system:SystemLifetime
    .decl .cls (⟨.ssnSystem, "SystemLifetime"⟩),
    .annot (⟨.ssnSystem, "SystemLifetime"⟩) (⟨.rdfs, "label"⟩) "System Lifetime",
    .annot (⟨.ssnSystem, "SystemLifetime"⟩) (⟨.skos, "definition"⟩) "Total useful life of a System (expressed as total life since manufacture, time in use, number of operations, etc.) in the specified Conditions.",
    .subClass (ca (⟨.ssnSystem, "SystemLifetime"⟩)) (ca (⟨.ssnSystem, "SurvivalProperty"⟩)),
    -- §5.1.2.31 ssn-system:BatteryLifetime
    .decl .cls (⟨.ssnSystem, "BatteryLifetime"⟩),
    .annot (⟨.ssnSystem, "BatteryLifetime"⟩) (⟨.rdfs, "label"⟩) "Battery Lifetime",
    .annot (⟨.ssnSystem, "BatteryLifetime"⟩) (⟨.skos, "definition"⟩) "Total useful life of a System's battery in the specified Conditions.",
    .subClass (ca (⟨.ssnSystem, "BatteryLifetime"⟩)) (ca (⟨.ssnSystem, "SurvivalProperty"⟩))
  ]

/-- The ontology `http://www.w3.org/ns/sosa/sampling/` (module file `sampling.ttl`). -/
def samplingOnto : Onto where
  iri := "http://www.w3.org/ns/sosa/sampling/"
  imports := ["http://www.w3.org/ns/sosa/", "http://www.w3.org/2004/02/skos/core"]
  axioms := [
    -- sampling:
    .decl .onto (⟨.sampling, ""⟩),
    -- §5.2.1.1 sampling:RelationshipNature
    .decl .cls (⟨.sampling, "RelationshipNature"⟩),
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.rdfs, "label"⟩) "Nature of relationship (between samples)",
    .subClass (ca (⟨.sampling, "RelationshipNature"⟩)) (ca (⟨.skos, "Concept"⟩)),
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "definition"⟩) "Members of this class indicate the nature of a relationship between two samples",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Adjacent flight-line",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Females",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Juveniles",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Males",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Pixel within image or scene",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Probe spot on polished specimen",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Specimen taken from borehole",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Split of core sample",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Station along a traverse",
    .annot (⟨.sampling, "RelationshipNature"⟩) (⟨.skos, "example"⟩) "Sub-sample with grain size smaller than specified seive mesh",
    -- §5.2.1.2 sampling:SampleRelationship
    .decl .cls (⟨.sampling, "SampleRelationship"⟩),
    .annot (⟨.sampling, "SampleRelationship"⟩) (⟨.rdfs, "label"⟩) "Sample relationship",
    .annot (⟨.sampling, "SampleRelationship"⟩) (⟨.skos, "definition"⟩) "Members of this class represent a relationship between a sample and another",
    -- §5.2.1.3 sampling:hasSampleRelationship
    .decl .oprop (⟨.sampling, "hasSampleRelationship"⟩),
    .domainIncludes (⟨.sampling, "hasSampleRelationship"⟩) (⟨.sosa, "Sample"⟩),
    .rangeIncludes (⟨.sampling, "hasSampleRelationship"⟩) (⟨.sampling, "SampleRelationship"⟩),
    .annot (⟨.sampling, "hasSampleRelationship"⟩) (⟨.rdfs, "label"⟩) "has sample relationship",
    .annot (⟨.sampling, "hasSampleRelationship"⟩) (⟨.skos, "definition"⟩) "Links a sample to a sample relationship (which links to a related sample)",
    -- §5.2.1.4 sampling:natureOfRelationship
    .decl .oprop (⟨.sampling, "natureOfRelationship"⟩),
    .domainIncludes (⟨.sampling, "natureOfRelationship"⟩) (⟨.sampling, "SampleRelationship"⟩),
    .rangeIncludes (⟨.sampling, "natureOfRelationship"⟩) (⟨.sampling, "RelationshipNature"⟩),
    .annot (⟨.sampling, "natureOfRelationship"⟩) (⟨.rdfs, "label"⟩) "nature of (sample) relationship",
    .annot (⟨.sampling, "natureOfRelationship"⟩) (⟨.skos, "definition"⟩) "Links a SampleRelationship to an indication of the nature of the relationship",
    -- §5.2.1.5 sampling:relatedSample
    .decl .oprop (⟨.sampling, "relatedSample"⟩),
    .domainIncludes (⟨.sampling, "relatedSample"⟩) (⟨.sampling, "SampleRelationship"⟩),
    .rangeIncludes (⟨.sampling, "relatedSample"⟩) (⟨.sosa, "Sample"⟩),
    .annot (⟨.sampling, "relatedSample"⟩) (⟨.rdfs, "label"⟩) "related sample",
    .annot (⟨.sampling, "relatedSample"⟩) (⟨.skos, "definition"⟩) "Links a sample relationship to the related sample"
  ]

end Owl2Verify.SemWeb.Full.SosaSsn
