import Owl2Verify.SemWeb.Full.SosaSsn.Core

/-!
# SOSA / SSN full translation, part 3: the stated alignments (Section 6) as data

Sections 6.1 (DUL), 6.2 (old SSN, "SSNX"), 6.3 (O&M), 6.4 (OBOE), 6.5 (PROV-O).  Each table row of
the document is one `Ax`.  Terms of the external ontologies are only names (the external
ontologies are parameters, see `externalOnto`).  Where the Turtle file of a module contains axioms
that the document's tables do not show (Section 6.3), they are added and flagged.
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

def dul (l : String) : Nm := ⟨.dul, l⟩
def old (l : String) : Nm := ⟨.oldssn, l⟩
def oboeN (l : String) : Nm := ⟨.oboe, l⟩
def iso (l : String) : Nm := ⟨.iso19156, l⟩
def provN (l : String) : Nm := ⟨.prov, l⟩
def spN (l : String) : Nm := ⟨.sosaProv, l⟩
def somN (l : String) : Nm := ⟨.sosaOm, l⟩

/-- `a rdfs:subClassOf b` between class names -/
def scn (a b : Nm) : Ax := .subClass (ca a) (ca b)
/-- `a owl:equivalentClass b` between class names -/
def ecn (a b : Nm) : Ax := .equivClass (ca a) (ca b)
/-- `p rdfs:subPropertyOf q` between property names -/
def spn (p q : Nm) : Ax := .subRole (rn p) (rn q)
/-- `p owl:equivalentProperty q` between property names -/
def epn (p q : Nm) : Ax := .equivRole (rn p) (rn q)

/-! ## 6.1 Dolce-Ultralite Alignment Module -/

/-- 6.1.2 "The following classes in SOSA and SSN can be aligned via a subclass relation". -/
def dulClassRows : List Ax := [
  scn (sosa "Procedure") (dul "Method"),
  scn (sosa "Sensor") (dul "Object"),
  scn (sosa "Observation") (dul "Event"),
  scn (ssn "Property") (dul "Quality"),
  scn (ssn "Stimulus") (dul "Event"),
  scn (ssn "System") (dul "Object"),
  scn (sosa "Platform") (dul "Object"),
  scn (ssn "Deployment") (dul "Event") ]

/-- 6.1.2 "For more complex alignments": `sosa:FeatureOfInterest subclass of
owl:unionOf ( dul:Event dul:Object dul:InformationEntity)`, `sosa:Result subclass of
owl:unionOf ( dul:Region dul:Object )` and the old-SSN Observation row. -/
def dulComplexRows : List Ax := [
  .subClass (ca (sosa "FeatureOfInterest"))
    (.union (ca (dul "Event")) (.union (ca (dul "Object")) (ca (dul "InformationEntity")))),
  .subClass (ca (sosa "Result")) (.union (ca (dul "Region")) (ca (dul "Object"))),
  .subClass (.inter (.compl (ca (old "Observation"))) (.someV (rn (old "observationResult")) .top))
    (ca (sosa "Observation")) ]

/-- 6.1.3 property alignments. -/
def dulPropertyRows : List Ax := [
  spn (ssn "hasProperty") (dul "hasQuality"),
  spn (ssn "isPropertyOf") (dul "isQualityOf"),
  spn (sosa "hosts") (dul "isLocationOf"),
  spn (sosa "isHostedBy") (dul "hasLocation"),
  spn (ssn "implementedBy") (dul "describes"),
  spn (ssn "implements") (dul "isDescribedBy"),
  spn (sosa "usedProcedure") (dul "hasParticipant"),
  spn (sosa "madeObservation") (dul "associatedWith"),
  spn (sosa "madeBySensor") (dul "associatedWith"),
  spn (sosa "observedProperty") (dul "associatedWith"),
  spn (sosa "hasResult") (dul "associatedWith"),
  spn (sosa "phenomenonTime") (dul "hasRegion"),
  spn (ssn "hasSubSystem") (dul "hasPart"),
  spn (ssn "deployedOnPlatform") (dul "associatedWith"),
  spn (ssn "deployedSystem") (dul "associatedWith"),
  spn (ssn "hasDeployment") (dul "associatedWith"),
  spn (ssn "inDeployment") (dul "associatedWith") ]

def dulRows : List Ax := dulClassRows ++ dulComplexRows ++ dulPropertyRows

/-! ## 6.2 SSNX Alignment Module (old SSN) -/

/-- 6.2.2 "direct equivalent classes in SOSA and SSN". -/
def ssnxEquivClassRows : List Ax := [
  ecn (old "FeatureOfInterest") (sosa "FeatureOfInterest"),
  ecn (old "Property") (ssn "Property"),
  ecn (old "System") (ssn "System"),
  ecn (old "Platform") (sosa "Platform"),
  ecn (old "Input") (ssn "Input"),
  ecn (old "Output") (ssn "Output"),
  ecn (old "Stimulus") (ssn "Stimulus"),
  ecn (old "MeasurementRange") (ssnS "MeasurementRange"),
  ecn (old "Sensor") (sosa "Sensor"),
  ecn (old "Condition") (ssnS "Condition"),
  ecn (old "Precision") (ssnS "Precision"),
  ecn (old "Sensitivity") (ssnS "Sensitivity"),
  ecn (old "OperatingProperty") (ssnS "OperatingProperty"),
  ecn (old "MaintenanceSchedule") (ssnS "MaintenanceSchedule"),
  ecn (old "OperatingPowerRange") (ssnS "OperatingPowerRange"),
  ecn (old "SurvivalProperty") (ssnS "SurvivalProperty"),
  ecn (old "BatteryLifetime") (ssnS "BatteryLifetime"),
  ecn (old "SystemLifetime") (ssnS "SystemLifetime") ]

/-- 6.2.2 "interpreted as superclasses of the corresponding ones in SSN-XG". -/
def ssnxSubClassRows : List Ax := [
  scn (old "Device") (sosa "Platform"),
  scn (old "Device") (ssn "System"),
  scn (old "Sensing") (sosa "Procedure"),
  scn (old "ObservationValue") (sosa "Result"),
  scn (old "MeasurementProperty") (ssnS "SystemProperty"),
  scn (old "Accuracy") (ssnS "Accuracy"),
  scn (old "DetectionLimit") (ssnS "DetectionLimit"),
  scn (old "Drift") (ssnS "Drift"),
  scn (old "Frequency") (ssnS "Frequency"),
  scn (old "Latency") (ssnS "Latency"),
  scn (old "Resolution") (ssnS "Resolution"),
  scn (old "ResponseTime") (ssnS "ResponseTime"),
  scn (old "Selectivity") (ssnS "Selectivity") ]

/-- helpers for the restriction rows of 6.2.2 -/
def allOld (c : Nm) (p : Nm) (d : Nm) : Ax := .subClass (ca c) (.allV (rn p) (ca d))
def someOld (c : Nm) (p : Nm) (d : Nm) : Ax := .subClass (ca c) (.someV (rn p) (ca d))
def minOld (c : Nm) (p : Nm) : Ax := .subClass (ca c) (.minC 0 (rn p) .top)
def qcOld (c : Nm) (p : Nm) (d : Nm) : Ax := .subClass (ca c) (.exactC 1 (rn p) (ca d))

/-- 6.2.2 "The more complex aligments of SSN-XG classes". -/
def ssnxComplexClassRows : List Ax := [
  -- oldssn:Process
  ecn (old "Process") (sosa "Procedure"),
  someOld (old "Process") (old "hasOutput") (old "Output"),
  allOld (old "Process") (old "hasInput") (old "Input"),
  allOld (old "Process") (old "hasOutput") (old "Output"),
  -- oldssn:Observation
  allOld (old "Observation") (old "featureOfInterest") (old "FeatureOfInterest"),
  allOld (old "Observation") (old "observationResult") (old "SensorOutput"),
  allOld (old "Observation") (old "observedBy") (old "Sensor"),
  allOld (old "Observation") (old "observedProperty") (old "Property"),
  allOld (old "Observation") (old "sensingMethodUsed") (old "Sensing"),
  minOld (old "Observation") (old "observationResultTime"),
  minOld (old "Observation") (old "observationSamplingTime"),
  minOld (old "Observation") (old "qualityOfObservation"),
  qcOld (old "Observation") (old "featureOfInterest") (old "FeatureOfInterest"),
  qcOld (old "Observation") (old "observedBy") (old "Sensor"),
  qcOld (old "Observation") (old "observedProperty") (old "Property"),
  qcOld (old "Observation") (old "sensingMethodUsed") (old "Sensing"),
  -- oldssn:SensorOutput
  scn (old "SensorOutput") (sosa "Result"),
  someOld (old "SensorOutput") (old "hasValue") (old "ObservationValue"),
  someOld (old "SensorOutput") (old "isProducedBy") (old "Sensor"),
  -- oldssn:ObservationValue
  scn (old "ObservationValue") (sosa "Result"),
  someOld (old "ObservationValue") (dul "isRegionFor") (old "SensorOutput"),
  -- oldssn:Deployment
  ecn (old "Deployment") (ssn "Deployment"),
  allOld (old "Deployment") (old "deployedOnPlatform") (old "Platform"),
  allOld (old "Deployment") (old "deployedSystem") (old "System"),
  -- oldssn:MeasurementCapability
  scn (old "MeasurementCapability") (ssnS "SystemCapability"),
  allOld (old "MeasurementCapability") (old "forProperty") (old "Property"),
  allOld (old "MeasurementCapability") (old "hasMeasurementProperty") (old "MeasurementProperty"),
  allOld (old "MeasurementCapability") (old "inCondition") (old "Condition"),
  -- oldssn:OperatingRange
  ecn (old "OperatingRange") (ssnS "OperatingRange"),
  allOld (old "OperatingRange") (old "hasOperatingProperty") (old "OperatingProperty"),
  allOld (old "OperatingRange") (old "inCondition") (old "Condition"),
  -- oldssn:SurvivalRange
  ecn (old "SurvivalRange") (ssnS "SurvivalRange"),
  allOld (old "SurvivalRange") (old "hasSurvivalProperty") (old "SurvivalProperty"),
  allOld (old "SurvivalRange") (old "inCondition") (old "Condition") ]

/-- 6.2.3 "direct equivalent properties" (as printed in the document). -/
def ssnxEquivPropRows : List Ax := [
  epn (old "hasProperty") (ssn "hasProperty"),
  epn (old "isPropertyOf") (ssn "isPropertyOf"),
  epn (old "attachedSystem") (sosa "hosts"),
  epn (old "onPlatform") (sosa "isHostedBy"),
  epn (old "hasInput") (ssn "hasInput"),
  epn (old "hasOutput") (ssn "hasOutput"),
  epn (old "implements") (ssn "implements"),
  epn (old "implementedBy") (ssn "implementedBy"),
  epn (old "sensingMethodUsed") (sosa "usedProcedure"),
  epn (old "featureOfInterest") (sosa "hasFeatureOfInterest"),
  epn (old "madeObservation") (sosa "madeObservation"),
  epn (old "observedBy") (sosa "madeBySensor"),
  epn (old "observedProperty") (sosa "observedProperty"),
  epn (old "detects") (ssn "detects"),
  epn (old "isProxyFor") (ssn "isProxyFor"),
  epn (old "hasValue") (sosa "hasResult"),
  epn (old "isProducedBy") (sosa "isResultOf"),
  epn (old "observationResult") (sosa "hasResult"),
  epn (old "observationSamplingTime") (sosa "phenomenonTime"),
  epn (old "qualityOfObservation") (ssnS "qualityOfObservation"),
  epn (old "hasSubSystem") (ssn "hasSubSystem"),
  epn (old "deployedOnPlatform") (ssn "deployedOnPlatform"),
  epn (old "deployedSystem") (ssn "deployedSystem"),
  epn (old "hasDeployment") (ssn "hasDeployment"),
  epn (old "inDeployment") (ssn "inDeployment"),
  epn (old "forProperty") (ssn "forProperty"),
  epn (old "inCondition") (ssnS "inCondition"),
  epn (old "hasSurvivalRange") (ssnS "hasSurvivalRange"),
  epn (old "hasSurvivalProperty") (ssnS "hasSurvivalProperty"),
  epn (old "hasOperatingRange") (ssnS "hasOperatingRange"),
  epn (old "hasOperatingProperty") (ssnS "hasOperatingProperty") ]

/-- 6.2.3 "Additional alignments from SSG-XG properties" (as printed, including the row
`oldssn:hasSurvivalRange sub-property of sosa:hasResult`). -/
def ssnxSubPropRows : List Ax := [
  spn (old "hasMeasurementCapability") (ssnS "hasSystemCapability"),
  spn (old "hasMeasurementProperty") (ssnS "hasSystemProperty"),
  spn (old "hasSurvivalRange") (sosa "hasResult") ]

/-- 6.2.3 the first printed chain of `oldssn:observes`. -/
def ssnxChain1 : Ax :=
  .chain [rn (old "hasMeasurementCapability"), rn (old "forProperty")] (rn (old "observes"))

/-- 6.2.3 the second printed chain of `oldssn:observes`. -/
def ssnxChain2 : Ax :=
  .chain [rn (old "madeObservation"), rn (old "observedProperty")] (rn (old "observes"))

/-- 6.2.3 "oldssn:observes equivalent property sosa:observes" with its two "property chain axiom" rows. -/
def ssnxObservesRows : List Ax :=
  [epn (old "observes") (sosa "observes"), ssnxChain1, ssnxChain2]

/-- All rows of 6.2 as printed. -/
def ssnxRows : List Ax :=
  ssnxEquivClassRows ++ ssnxSubClassRows ++ ssnxComplexClassRows ++ ssnxEquivPropRows ++
  ssnxSubPropRows ++ ssnxObservesRows

/-- The printed rows of 6.2 without the first chain of `oldssn:observes`
(`hasMeasurementCapability ∘ forProperty`), the chain the change log says was removed.
Correction (completion pass, after review NVOCB-3 and NVOCB-8): this is NOT a transcription of the
served file `http://www.w3.org/2017/01/ssn-ssnx/`.  The served file also lacks the
`qualifiedCardinality 1` row on `oldssn:sensingMethodUsed` (it has only `allValuesFrom`) and the
row `oldssn:hasSurvivalRange ⊑ sosa:hasResult`, states `oldssn:hasValue` and
`oldssn:observationResult` as sub-properties of `sosa:hasResult` (errata 6) and
`oldssn:FeatureOfInterest ⊑ sosa:FeatureOfInterest` (errata 7), and contains the rest of the old
SSN ontology.  The served file is `ssnxFileAxioms` (`AlignFiles`). -/
def ssnxRowsFile : List Ax := ssnxRows.filter (· != ssnxChain1)

/-! ## 6.3 O&M Alignment Module -/

def omC (l : String) : Nm := iso l

/-- 6.3.3 "Three utility classes are defined locally". -/
def omUtilityDecls : List Ax := [
  .decl .cls (somN "ActuationProcedure"), .decl .cls (somN "ObservationProcedure"),
  .decl .cls (somN "SamplingProcedure"),
  .annot (somN "ActuationProcedure") (rdfsN "comment") "Actuation procedures or recipes",
  .annot (somN "ObservationProcedure") (rdfsN "comment") "Observation procedures or recipes",
  .annot (somN "SamplingProcedure") (rdfsN "comment")
    "Sampling, sample preparation or processing procedures or recipes" ]

/-- 6.3.4 class alignments. -/
def omClassRows : List Ax := [
  ecn (omC "om/OM_Observation") (sosa "Observation"),
  .equivClass (ca (omC "om/OM_Process")) (.union (ca (sosa "Sensor")) (ca (somN "ObservationProcedure"))),
  ecn (omC "sf/SF_SamplingFeature") (sosa "Sample"),
  .equivClass (ca (omC "sp/SF_Process")) (.union (ca (sosa "Sampler")) (ca (somN "SamplingProcedure"))),
  scn (omC "sp/PreparationStep") (sosa "Sampling"),
  scn (sosa "FeatureOfInterest") (omC "gfi/GFI_DomainFeature"),
  scn (sosa "Actuator") (omC "gfi/GFI_Feature"),
  scn (sosa "Platform") (omC "gfi/GFI_Feature") ]

/-- 6.3.5 property alignments. -/
def omPropertyRows : List Ax := [
  epn (omC "om/OM_Observation.featureOfInterest") (sosa "hasFeatureOfInterest"),
  epn (omC "om/OM_Observation.observedProperty") (sosa "observedProperty"),
  epn (omC "om/OM_Observation.phenomenonTime") (sosa "phenomenonTime"),
  epn (omC "sf/SF_SamplingFeature.sampledFeature") (sosa "isSampleOf"),
  spn (omC "om/OM_Observation.procedure") (sosa "usedProcedure"),
  spn (omC "sp/SF_Specimen.samplingMethod") (sosa "usedProcedure"),
  spn (omC "om/OM_Observation.result") (sosa "hasResult"),
  .subData (omC "om/OM_Observation.resultTime") (sosa "resultTime"),
  .subData (omC "sp/SF_Specimen.samplingTime") (sosa "resultTime"),
  .subData (omC "sp/PreparationStep.time") (sosa "resultTime"),
  spn (omC "sp/SF_Specimen.processingDetails") (sosa "isResultOf"),
  spn (omC "sfs/SF_SpatialSamplingFeature.hostedProcedure") (sosa "hosts") ]

/-- Axioms of the file `http://www.w3.org/ns/sosa/om` that Section 6.3's tables do not print:
`sosa:Procedure` as disjoint union of the three utility classes, their pairwise disjointness and
their subclass links to `OM_Process` and `SF_Process`.  Flagged: from the file, not the text. -/
def omFileOnlyRows : List Ax := [
  .disjointUnion (sosa "Procedure")
    [ca (somN "ActuationProcedure"), ca (somN "ObservationProcedure"), ca (somN "SamplingProcedure")],
  scn (somN "ActuationProcedure") (sosa "Procedure"),
  scn (somN "ObservationProcedure") (sosa "Procedure"),
  scn (somN "SamplingProcedure") (sosa "Procedure"),
  scn (somN "ObservationProcedure") (omC "om/OM_Process"),
  scn (somN "SamplingProcedure") (omC "sp/SF_Process"),
  .disjointWith (ca (somN "ActuationProcedure")) (ca (somN "ObservationProcedure")),
  .disjointWith (ca (somN "ActuationProcedure")) (ca (somN "SamplingProcedure")),
  .disjointWith (ca (somN "ObservationProcedure")) (ca (somN "SamplingProcedure")) ]

def omRows : List Ax := omUtilityDecls ++ omClassRows ++ omPropertyRows

/-! ## 6.4 OBOE Alignment Module -/

/-- 6.4.2 class alignments (the table: `oboe:Measurement subclass of sosa:Observation`). -/
def oboeClassRows : List Ax := [
  scn (oboeN "Measurement") (sosa "Observation"),
  ecn (oboeN "Characteristic") (sosa "ObservableProperty"),
  ecn (oboeN "Protocol") (sosa "Procedure"),
  scn (sosa "FeatureOfInterest") (oboeN "Entity"),
  scn (sosa "Result") (oboeN "Entity") ]

/-- 6.4.3 property alignments (the table says "equivalent property" for `hasValue`,
`usesProtocol`, `usesMethod`; the sentence below the table says they are sub-properties). -/
def oboePropertyRowsTable : List Ax := [
  epn (oboeN "ofCharacteristic") (sosa "observedProperty"),
  epn (oboeN "hasValue") (sosa "hasResult"),
  epn (oboeN "usesProtocol") (sosa "usedProcedure"),
  epn (oboeN "usesMethod") (sosa "usedProcedure") ]

/-- The reading of the sentence "oboe:hasValue, oboe:usesProtocol and oboe:usesMethod are
sub-properties of the corresponding SOSA properties". -/
def oboePropertyRowsText : List Ax := [
  epn (oboeN "ofCharacteristic") (sosa "observedProperty"),
  spn (oboeN "hasValue") (sosa "hasResult"),
  spn (oboeN "usesProtocol") (sosa "usedProcedure"),
  spn (oboeN "usesMethod") (sosa "usedProcedure") ]

/-- 6.4.3 "a property-chain axiom is required": `sosa:hasFeatureOfInterest property-chain axiom
[oboe:measurementFor, oboe:ofEntity]`. -/
def oboeChainRow : Ax :=
  .chain [rn (oboeN "measurementFor"), rn (oboeN "ofEntity")] (rn (sosa "hasFeatureOfInterest"))

/-- 6.4.3 `hasMeasurement` / `measurementFor` and `rdfs:member`. -/
def oboeMemberRows : List Ax := [
  spn (oboeN "hasMeasurement") (rdfsN "member"),
  .subRole (rn (oboeN "measurementFor")) (ri (rdfsN "member")) ]

def oboeRows : List Ax :=
  oboeClassRows ++ oboePropertyRowsTable ++ [oboeChainRow] ++ oboeMemberRows

/-! ## 6.5 PROV Alignment Module -/

/-- 6.5.2 class alignments. -/
def provClassRows : List Ax := [
  scn (sosa "Observation") (provN "Activity"),
  scn (sosa "Actuation") (provN "Activity"),
  scn (sosa "Sampling") (provN "Activity"),
  scn (sosa "Sensor") (provN "Agent"), scn (sosa "Sensor") (provN "Entity"),
  scn (sosa "Actuator") (provN "Agent"), scn (sosa "Actuator") (provN "Entity"),
  scn (sosa "Sampler") (provN "Agent"), scn (sosa "Sampler") (provN "Entity"),
  scn (sosa "Procedure") (provN "Plan"),
  scn (sosa "FeatureOfInterest") (provN "Entity"),
  scn (sosa "ObservableProperty") (provN "Entity"),
  scn (sosa "Platform") (provN "Entity"),
  scn (sosa "Result") (provN "Entity"),
  scn (sosa "Sample") (provN "Entity") ]

/-- 6.5.3 "simple alignments with PROV properties"; the row for `sosa:invokedBy` is printed in the
document although SOSA/SSN define no such property.  Review (NVOCB-6): it is a stale row, since the
change log records "Renamed invokes and invokedBy to madeActuation and madeByActuator", the same
table has the `sosa:madeByActuator` row, and the served file `sosa-prov.ttl` (`provFileAxioms`) has
no `invokedBy` row. -/
def provPropertyRows : List Ax := [
  spn (sosa "madeByActuator") (provN "wasAssociatedWith"),
  spn (sosa "hasFeatureOfInterest") (provN "used"),
  spn (sosa "hasResult") (provN "generated"),
  spn (sosa "invokedBy") (provN "wasAssociatedWith"),
  spn (sosa "isResultOf") (provN "wasGeneratedBy"),
  spn (sosa "isSampleOf") (provN "wasDerivedFrom"),
  spn (sosa "madeBySampler") (provN "wasAssociatedWith"),
  spn (sosa "madeBySensor") (provN "wasAssociatedWith"),
  .subData (sosa "resultTime") (provN "endedAtTime") ]

/-- 6.5.3 the two new sub-properties of PROV properties and the chain defining
`sosa:usedProcedure`. -/
def provChainRows : List Ax := [
  .decl .oprop (spN "eventAssociation"), .decl .oprop (spN "hadProcedure"),
  spn (spN "eventAssociation") (provN "qualifiedAssociation"),
  .domain (rn (spN "eventAssociation"))
    (.union (ca (sosa "Observation")) (.union (ca (sosa "Actuation")) (ca (sosa "Sampling")))),
  spn (spN "hadProcedure") (provN "hadPlan"),
  .range (rn (spN "hadProcedure")) (ca (sosa "Procedure")),
  .chain [rn (spN "eventAssociation"), rn (spN "hadProcedure")] (rn (sosa "usedProcedure")) ]

def provRows : List Ax := provClassRows ++ provPropertyRows ++ provChainRows

end Owl2Verify.SemWeb.Full.SosaSsn
