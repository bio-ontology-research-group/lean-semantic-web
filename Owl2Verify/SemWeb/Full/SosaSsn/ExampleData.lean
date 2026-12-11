import Owl2Verify.SemWeb.Full.SosaSsn.Engine

/-!
# SOSA / SSN full translation, part 6: the document's worked examples as facts

Every example of Sections 7.3 to 7.5 and Appendix B whose Turtle uses SOSA/SSN terms is
transcribed to the facts the engine understands: class assertions, object property assertions and
data property assertions about named individuals.  Triples whose predicate is outside SOSA, SSN
and the System Capabilities vocabulary (labels, QUDT, GeoSPARQL, schema.org, `time:hasBeginning`
...) are omitted; blank nodes get fresh names `_b1`, `_b2`, ...; typed literals keep only their
lexical form.  The examples are written as printed (including the printed errors: the
corrections of the errata are separate definitions where relevant).
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

/-- the individual named `s` of the example data -/
def ind (s : String) : Nm := exN s
def tA (a : String) (c : Nm) : Fact := .ty (ind a) c
def rA (a : String) (p : Nm) (b : String) : Fact := .rl (ind a) p (ind b)
def dA (a : String) (p : Nm) (v : String) : Fact := .dv (ind a) p v

/-- Parameter: the OWL-Time axioms the examples rely on (`time:Instant` and `time:Interval` are
`time:TemporalEntity`s); the specification delegates time to OWL-Time. -/
def timeAxioms : List Ax := [
  .subClass (ca (timeN "Instant")) (ca (timeN "TemporalEntity")),
  .subClass (ca (timeN "Interval")) (ca (timeN "TemporalEntity")) ]

/-- SOSA core axioms plus the OWL-Time parameter. -/
def coreAxs : List Ax := sosaOnto.axioms ++ timeAxioms
/-- SOSA, SSN, System Capabilities and Sample Relations axioms plus the OWL-Time parameter. -/
def fullAxs : List Ax :=
  sosaOnto.axioms ++ ssnOnto.axioms ++ ssnSystemOnto.axioms ++ samplingOnto.axioms ++ timeAxioms

/-! ## 7.4 Generic or specific instances of ssn:Property -/

/-- Example 4 (properties generic to all features of interest). -/
def ex4 : List Fact := [
  tA "ex:Temperature" (ssn "Property"),
  tA "office/1" (sosa "FeatureOfInterest"), rA "office/1" (ssn "hasProperty") "ex:Temperature",
  tA "Observation/1" (sosa "Observation"), rA "Observation/1" (sosa "observedProperty") "ex:Temperature",
  rA "Observation/1" (sosa "hasFeatureOfInterest") "office/1",
  tA "office/2" (sosa "FeatureOfInterest"), rA "office/2" (ssn "hasProperty") "ex:Temperature",
  tA "Observation/2" (sosa "Observation"), rA "Observation/2" (sosa "observedProperty") "ex:Temperature",
  rA "Observation/2" (sosa "hasFeatureOfInterest") "office/2" ]

/-- Example 5 (properties specific to a feature of interest); the class-level triples
`ex:Temperature a owl:Class ; rdfs:subClassOf ssn:Property` are about the class `ex:Temperature`
and are not individual facts. -/
def ex5 : List Fact := [
  tA "office/1" (sosa "FeatureOfInterest"), rA "office/1" (ssn "hasProperty") "office/1/temperature",
  tA "office/1/temperature" (exN "Temperature"), tA "office/1/temperature" (ssn "Property"),
  tA "Observation/1" (sosa "Observation"),
  rA "Observation/1" (sosa "observedProperty") "office/1/temperature",
  rA "Observation/1" (sosa "hasFeatureOfInterest") "office/1",
  tA "office/2" (sosa "FeatureOfInterest"), rA "office/2" (ssn "hasProperty") "office/2/temperature",
  tA "office/2/temperature" (exN "Temperature"), tA "office/2/temperature" (ssn "Property"),
  tA "Observation/2" (sosa "Observation"),
  rA "Observation/2" (sosa "observedProperty") "office/2/temperature",
  rA "Observation/2" (sosa "hasFeatureOfInterest") "office/2" ]

/-! ## 7.5 Generic or specific instances of ssn:System -/

/-- Example 6 (systems generic). -/
def ex6 : List Fact := [
  tA "ex:TemperatureSensor" (ssn "System"),
  tA "Observation/1" (sosa "Observation"), rA "Observation/1" (sosa "madeBySensor") "ex:TemperatureSensor",
  tA "Observation/2" (sosa "Observation"), rA "Observation/2" (sosa "madeBySensor") "ex:TemperatureSensor",
  rA "ex:TemperatureSensor" (ssnS "hasOperatingRange") "ex:TemperatureSensorOperatingRange",
  tA "ex:TemperatureSensorOperatingRange" (ssnS "OperatingRange"),
  rA "ex:TemperatureSensorOperatingRange" (ssnS "inCondition") "ex:NormalTemperatureCondition",
  rA "ex:TemperatureSensorOperatingRange" (ssnS "inCondition") "ex:NormalHumidityCondition" ]

/-- Example 7 (systems specific); the class-level triples are omitted as for Example 5. -/
def ex7 : List Fact := [
  tA "TemperatureSensor/1" (exN "TemperatureSensor"), tA "TemperatureSensor/1" (ssn "System"),
  tA "Observation/1" (sosa "Observation"), rA "Observation/1" (sosa "madeBySensor") "TemperatureSensor/1",
  tA "TemperatureSensor/2" (exN "TemperatureSensor"), tA "TemperatureSensor/2" (ssn "System"),
  tA "Observation/2" (sosa "Observation"), rA "Observation/2" (sosa "madeBySensor") "TemperatureSensor/2",
  rA "TemperatureSensor/1" (ssnS "hasOperatingRange") "ex:TemperatureSensorOperatingRange",
  rA "TemperatureSensor/1" (ssnS "hasOperatingRange") "moreSpecificTemperatureSensorOperatingRange",
  tA "moreSpecificTemperatureSensorOperatingRange" (ssnS "OperatingRange"),
  rA "moreSpecificTemperatureSensorOperatingRange" (ssnS "inCondition") "modeSpecificTemperatureCondition",
  rA "moreSpecificTemperatureSensorOperatingRange" (ssnS "inCondition") "modeSpecificHumidityCondition" ]

/-! ## B.1 iPhone Barometer (Example 8), using only the SOSA core -/

def ex8 : List Fact := [
  tA "earthAtmosphere" (sosa "FeatureOfInterest"),
  tA "iphone7" (sosa "Platform"), rA "iphone7" (sosa "hosts") "BMP282",
  tA "BMP282" (sosa "Sensor"), rA "BMP282" (sosa "observes") "atmosphericPressure",
  tA "Observation/346344" (sosa "Observation"),
  rA "Observation/346344" (sosa "observedProperty") "atmosphericPressure",
  rA "Observation/346344" (sosa "hasFeatureOfInterest") "earthAtmosphere",
  rA "Observation/346344" (sosa "madeBySensor") "BMP282",
  dA "Observation/346344" (sosa "hasSimpleResult") "1021.45 hPa",
  dA "Observation/346344" (sosa "resultTime") "2017-06-06T12:36:12Z",
  tA "Observation/346345" (sosa "Observation"),
  rA "Observation/346345" (sosa "observedProperty") "atmosphericPressure",
  rA "Observation/346345" (sosa "hasFeatureOfInterest") "earthAtmosphere",
  rA "Observation/346345" (sosa "madeBySensor") "BMP282",
  rA "Observation/346345" (sosa "hasResult") "_b1",
  tA "_b1" (exN "QuantityValue"),
  rA "Observation/346345" (sosa "resultTime") "_b2",
  tA "_b2" (timeN "Instant") ]

/-! ## B.2 Coal Oil Point Reserve (Example 9) -/

/-- Example 9 as printed: it declares `@prefix sosa: <http://www.w3.org/ns/sosa#>` (no final slash),
so its `sosa:` terms are in the near-miss namespace `sosaHash`; the `sosa:hasSample <COPR_SL>`
names an individual that is never defined (the sample is called `COPR_Station_Location`). -/
def ex9 : List Fact :=
  let s (l : String) : Nm := ⟨.sosaHash, l⟩
  [ tA "COPR" (s "FeatureOfInterest"), rA "COPR" (s "hasSample") "COPR_SL",
    tA "COPR_Station_Location" (s "Sample"), rA "COPR_Station_Location" (s "isSampleOf") "COPR",
    tA "COPR_Station" (s "Platform"), rA "COPR_Station" (s "hosts") "COPR-HMP45C-L",
    tA "COPR-HMP45C-L" (s "Platform"), rA "COPR-HMP45C-L" (s "hosts") "HUMICAP-H",
    rA "COPR-HMP45C-L" (s "isHostedBy") "COPR_Station",
    tA "HUMICAP-H" (s "Sensor"), rA "HUMICAP-H" (s "isHostedBy") "COPR-HMP45C-L",
    tA "RelativeHumidity" (s "ObservableProperty"),
    tA "MeasuringRelativeHumidity" (s "Procedure"),
    tA "RH_avg" (s "Observation"), rA "RH_avg" (s "madeBySensor") "HUMICAP-H",
    rA "RH_avg" (s "hasFeatureOfInterest") "COPR_Station_Location",
    dA "RH_avg" (s "hasSimpleResult") "92.5 %", dA "RH_avg" (s "resultTime") "2017-06-02-T03:00:00-7:00",
    rA "RH_avg" (s "observedProperty") "RelativeHumidity",
    rA "RH_avg" (s "usedProcedure") "MeasuringRelativeHumidity" ]

/-- Example 9 with the namespace repaired to `http://www.w3.org/ns/sosa/` (everything else as
printed). -/
def ex9fixed : List Fact := ex9.map fun
  | .ty a c => .ty a (if c.ns == .sosaHash then ⟨.sosa, c.l⟩ else c)
  | .rl a p b => .rl a (if p.ns == .sosaHash then ⟨.sosa, p.l⟩ else p) b
  | .dv a p v => .dv a (if p.ns == .sosaHash then ⟨.sosa, p.l⟩ else p) v

/-! ## B.3 apartment 134 (Example 10) -/

/-- Example 10 as printed.  The printed predicates `sosa:actuationMadeBy` (errata entry 5) and
`sosa:hasSimplResult` (errata entry 9) are not in the vocabulary.  (Completion pass: the typing of
the result node `_b1` and the two `madeObservation` triples of `tempSensor/23` for `/4573` and
`/4574`, missing from the first transcription, were added.) -/
def ex10 : List Fact := [
  tA "Observation/235714" (sosa "Observation"),
  rA "Observation/235714" (sosa "observedProperty") "apartment/134/electricConsumption",
  rA "Observation/235714" (sosa "madeBySensor") "sensor/926",
  rA "Observation/235714" (sosa "hasResult") "_b1",
  tA "_b1" (⟨.qudt, "QuantityValue"⟩),
  rA "Observation/235714" (sosa "phenomenonTime") "_b2",
  tA "_b2" (timeN "Interval"),
  dA "Observation/235714" (sosa "resultTime") "2017-04-16T00:00:12+00:00",
  tA "sensor/926" (sosa "Sensor"),
  rA "sensor/926" (sosa "observes") "apartment/134/electricConsumption",
  rA "sensor/926" (sosa "madeObservation") "Observation/235714",
  rA "sensor/926" (sosa "madeObservation") "Observation/235715",
  rA "sensor/926" (sosa "madeObservation") "Observation/235716",
  tA "tempSensor/23" (sosa "Sensor"), rA "tempSensor/23" (sosa "observes") "tempSensor/23#temperature",
  rA "tempSensor/23" (sosa "madeObservation") "tempSensor/23/4572",
  rA "tempSensor/23" (sosa "madeObservation") "tempSensor/23/4573",
  rA "tempSensor/23" (sosa "madeObservation") "tempSensor/23/4574",
  tA "apartment/134/electricConsumption" (sosa "ObservableProperty"),
  rA "apartment/134/electricConsumption" (sosa "isObservedBy") "sensor/926",
  tA "Observation/235754" (sosa "Observation"), rA "Observation/235754" (sosa "madeBySensor") "sensor/926",
  tA "window" (sosa "FeatureOfInterest"), rA "window" (ssn "hasProperty") "window/104#state",
  tA "window/104#state" (sosa "ActuatableProperty"), rA "window/104#state" (sosa "isActedOnBy") "actuation/188",
  tA "windowCloser/987" (sosa "Actuator"), rA "windowCloser/987" (sosa "madeActuation") "actuation/188",
  rA "windowCloser/987" (ssn "forProperty") "window/104#state",
  tA "actuation/188" (sosa "Actuation"), rA "actuation/188" (sosa "actsOnProperty") "window/104#state",
  rA "actuation/188" (sosa "actuationMadeBy") "windowCloser/987",
  dA "actuation/188" (sosa "hasSimplResult") "true",
  dA "actuation/188" (sosa "resultTime") "2017-04-18T17:24:00+02:00" ]

/-! ## B.4 Tree height measurement (Example 12) -/

/-- Example 12 as printed.  `<observation/1087>` observes `<tree/124/height>` while the property of
tree 124 is `<tree/124#height>`; `<tree/125#height> ssn:isPropertyOf <tree/124>`. -/
def ex12 : List Fact := [
  tA "rangefinder/30" (sosa "Sensor"),
  tA "observation/1087" (sosa "Observation"),
  rA "observation/1087" (sosa "hasFeatureOfInterest") "tree/124",
  rA "observation/1087" (sosa "observedProperty") "tree/124/height",
  rA "observation/1087" (sosa "madeBySensor") "rangefinder/30",
  rA "observation/1087" (sosa "hasResult") "_b1",
  tA "tree/124" (sosa "FeatureOfInterest"), rA "tree/124" (ssn "hasProperty") "tree/124#height",
  tA "tree/124#height" (sosa "ObservableProperty"), tA "tree/124#height" (ssn "Property"),
  rA "tree/124#height" (ssn "isPropertyOf") "tree/124",
  tA "observation/1088" (sosa "Observation"),
  rA "observation/1088" (sosa "hasFeatureOfInterest") "tree/125",
  rA "observation/1088" (sosa "observedProperty") "tree/125/height",
  rA "observation/1088" (sosa "madeBySensor") "rangefinder/30",
  rA "observation/1088" (sosa "hasResult") "_b2",
  tA "tree/125" (sosa "FeatureOfInterest"), rA "tree/125" (ssn "hasProperty") "tree/125#height",
  tA "tree/125#height" (sosa "ObservableProperty"), tA "tree/125#height" (ssn "Property"),
  rA "tree/125#height" (ssn "isPropertyOf") "tree/124" ]

/-! ## B.5 Seismographs (Example 14) -/

def ex14 : List Fact := [
  tA "earth" (sosa "FeatureOfInterest"),
  tA "VCAB" (sosa "Sensor"), rA "VCAB" (sosa "observes") "VCAB#groundDisplacementSpeed",
  tA "VCAB#location" (sosa "FeatureOfInterest"), rA "VCAB#location" (sosa "isSampleOf") "earth",
  tA "VCAB#groundDisplacementSpeed" (sosa "ObservableProperty"),
  tA "VCAB#groundDisplacementSpeed" (ssn "Property"),
  rA "VCAB#groundDisplacementSpeed" (sosa "isObservedBy") "VCAB",
  tA "VCAB?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "Observation"),
  rA "VCAB?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "madeBySensor") "VCAB",
  rA "VCAB?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "hasFeatureOfInterest") "VCAB#location",
  rA "VCAB?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "observedProperty") "VCAB#groundDisplacementSpeed",
  rA "VCAB?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "hasResult") "_b1",
  dA "VCAB?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "resultTime") "2017-04-18T08:23:00-07:00",
  rA "VCAB#location" (ssn "hasProperty") "VCAB#groundDisplacementSpeed" ]

/-! ## B.6 Number of sunspots (Example 16) -/

def ex16 : List Fact := [
  tA "Observation/7536" (sosa "Observation"),
  rA "Observation/7536" (sosa "observedProperty") "Sun#sunspotNumber",
  dA "Observation/7536" (sosa "hasSimpleResult") "66",
  rA "Observation/7536" (sosa "phenomenonTime") "_b1", tA "_b1" (timeN "Instant"),
  dA "Observation/7536" (sosa "resultTime") "2017-03-31T12:00:00+00:00" ]

/-! ## B.7 Wind sensor spinning cups (Example 17) -/

def ex17 : List Fact := [
  tA "windSensor/14" (sosa "Sensor"), rA "windSensor/14" (sosa "observes") "location/4687#windSpeed",
  rA "windSensor/14" (sosa "madeObservation") "observation/147",
  rA "windSensor/14" (sosa "madeObservation") "observation/148",
  rA "windSensor/14" (ssn "detects") "observation/147#spinningCupsMovement",
  rA "windSensor/14" (ssn "detects") "observation/148#spinningCupsMovement",
  tA "observation/147" (sosa "Observation"),
  rA "observation/147" (sosa "observedProperty") "location/4687#windSpeed",
  rA "observation/147" (sosa "madeBySensor") "windSensor/14",
  rA "observation/147" (ssn "wasOriginatedBy") "observation/147#spinningCupsMovement",
  dA "observation/147" (sosa "resultTime") "2017-04-12T12:00:00Z",
  dA "observation/147" (sosa "hasSimpleResult") "47 km/h",
  tA "observation/147#spinningCupsMovement" (ssn "Stimulus"),
  rA "observation/147#spinningCupsMovement" (ssn "isProxyFor") "location/4687#windSpeed",
  tA "observation/148" (sosa "Observation"),
  rA "observation/148" (sosa "observedProperty") "location/4687#windSpeed",
  rA "observation/148" (sosa "madeBySensor") "windSensor/14",
  rA "observation/148" (ssn "wasOriginatedBy") "observation/148#spinningCupsMovement",
  dA "observation/148" (sosa "resultTime") "2017-04-12T12:01:00Z",
  dA "observation/148" (sosa "hasSimpleResult") "43 km/h",
  tA "observation/148#spinningCupsMovement" (ssn "Stimulus"),
  rA "observation/148#spinningCupsMovement" (ssn "isProxyFor") "location/4687#windSpeed" ]

/-! ## B.8 Ice Core (Example 19) -/

def ex19 : List Fact := [
  tA "AntarcticIceSheet" (sosa "FeatureOfInterest"),
  rA "AntarcticIceSheet" (sosa "hasSample") "iceCore/12",
  rA "AntarcticIceSheet" (sosa "hasSample") "iceCore/13",
  rA "AntarcticIceSheet" (sosa "hasSample") "iceCore/14",
  tA "iceCore/12" (sosa "Sample"), rA "iceCore/12" (sosa "isSampleOf") "AntarcticIceSheet",
  rA "iceCore/12" (sosa "isResultOf") "WellDrilling/4578",
  rA "iceCore/12" (sosa "madeBySampler") "thermalDrill/2",
  tA "WellDrilling/4578" (sosa "Sampling"),
  rA "WellDrilling/4578" (sosa "hasResult") "iceCore/12",
  rA "WellDrilling/4578" (sosa "madeBySampler") "thermalDrill/2",
  dA "WellDrilling/4578" (sosa "resultTime") "2017-04-03T11:12:00Z",
  rA "WellDrilling/4578" (sosa "hasFeatureOfInterest") "AntarcticIceSheet",
  tA "iceCore/12#observation" (sosa "Observation"),
  rA "iceCore/12#observation" (sosa "observedProperty") "iceCore/12#CO2",
  dA "iceCore/12#observation" (sosa "hasSimpleResult") "240",
  rA "iceCore/12#CO2" (ssn "isPropertyOf") "iceCore/12" ]

/-! ## B.9 DHT22 Description (Example 21) -/

/-- Example 21 as printed (the schema.org `PropertyValue` typing and values are omitted).  The
printed example uses `<NormalTemperatureCondition>` in `inCondition` but defines
`<NormalOperatingCondition>`, and lists `<...Repeatability>` while defining `...Precision`. -/
def ex21 : List Fact := [
  tA "DHT22#Procedure" (sosa "Procedure"), rA "DHT22#Procedure" (ssn "hasOutput") "DHT22#output",
  tA "DHT22#output" (ssn "Output"),
  tA "DHT22/4578" (ssn "System"),
  rA "DHT22/4578" (ssn "hasSubSystem") "DHT22/4578#TemperatureSensor",
  rA "DHT22/4578" (ssn "hasSubSystem") "DHT22/4578#HumiditySensor",
  tA "DHT22/4578#TemperatureSensor" (sosa "Sensor"), tA "DHT22/4578#TemperatureSensor" (ssn "System"),
  rA "DHT22/4578#TemperatureSensor" (ssnS "hasOperatingRange") "DHT22/4578#TemperatureSensorOperatingRange",
  rA "DHT22/4578#TemperatureSensor" (ssnS "hasSystemCapability") "DHT22/4578#TemperatureSensorCapability",
  rA "DHT22/4578#TemperatureSensor" (ssn "implements") "DHT22#Procedure",
  tA "DHT22/4578#HumiditySensor" (sosa "Sensor"), tA "DHT22/4578#HumiditySensor" (ssn "System"),
  rA "DHT22/4578#HumiditySensor" (ssnS "hasOperatingRange") "DHT22/4578#HumiditySensorOperatingRange",
  rA "DHT22/4578#HumiditySensor" (ssn "implements") "DHT22#Procedure",
  tA "DHT22/4578#TemperatureSensorOperatingRange" (ssnS "OperatingRange"),
  rA "DHT22/4578#TemperatureSensorOperatingRange" (ssnS "inCondition") "NormalTemperatureCondition",
  rA "DHT22/4578#TemperatureSensorOperatingRange" (ssnS "inCondition") "NormalHumidityCondition",
  tA "DHT22/4578#HumiditySensorOperatingRange" (ssnS "OperatingRange"),
  rA "DHT22/4578#HumiditySensorOperatingRange" (ssnS "inCondition") "NormalTemperatureCondition",
  rA "DHT22/4578#HumiditySensorOperatingRange" (ssnS "inCondition") "NormalHumidityCondition",
  tA "NormalOperatingCondition" (ssnS "Condition"), tA "NormalHumidityCondition" (ssnS "Condition"),
  tA "DHT22/4578#TemperatureSensorCapability" (ssn "Property"),
  tA "DHT22/4578#TemperatureSensorCapability" (ssnS "SystemCapability"),
  rA "DHT22/4578#TemperatureSensorCapability" (ssnS "inCondition") "NormalTemperatureCondition",
  rA "DHT22/4578#TemperatureSensorCapability" (ssnS "inCondition") "NormalHumidityCondition",
  rA "DHT22/4578#TemperatureSensorCapability" (ssnS "hasSystemProperty") "DHT22/4578#TemperatureSensorAccuracy",
  rA "DHT22/4578#TemperatureSensorCapability" (ssnS "hasSystemProperty") "DHT22/4578#TemperatureSensorSensitivity",
  rA "DHT22/4578#TemperatureSensorCapability" (ssnS "hasSystemProperty") "DHT22/4578#TemperatureSensorRepeatability",
  rA "DHT22/4578#TemperatureSensorCapability" (ssnS "hasSystemProperty") "DHT22/4578#TemperatureSensorFrequency",
  tA "DHT22/4578#TemperatureSensorAccuracy" (ssn "Property"),
  tA "DHT22/4578#TemperatureSensorAccuracy" (ssnS "Accuracy"),
  tA "DHT22/4578#TemperatureSensorSensitivity" (ssn "Property"),
  tA "DHT22/4578#TemperatureSensorSensitivity" (ssnS "Sensitivity"),
  tA "DHT22/4578#TemperatureSensorSensitivity" (ssnS "Resolution"),
  tA "DHT22/4578#TemperatureSensorPrecision" (ssn "Property"),
  tA "DHT22/4578#TemperatureSensorPrecision" (ssnS "Precision"),
  tA "DHT22/4578#TemperatureSensorFrequency" (ssn "Property"),
  tA "DHT22/4578#TemperatureSensorFrequency" (ssnS "Frequency"),
  tA "observation/1087" (sosa "Observation"),
  rA "observation/1087" (sosa "madeBySensor") "DHT22/4578#TemperatureSensor",
  rA "observation/1087" (sosa "usedProcedure") "DHT22#Procedure",
  rA "observation/1087" (ssnS "qualityOfObservation") "observation/1087#quality" ]

/-! ## B.10 DHT22 Deployment (Example 23) -/

/-- Example 23 as printed (before the errata correction of entry 2 and including
`<Room145Deployment> ssn:deployedOnPlatform <Room245/east>`). -/
def ex23 : List Fact := [
  tA "Room145" (sosa "FeatureOfInterest"),
  rA "Room145" (sosa "hasSample") "Room145/east", rA "Room145" (sosa "hasSample") "Room145/south",
  tA "Room145/east" (sosa "Sample"), tA "Room145/east" (sosa "FeatureOfInterest"),
  tA "Room145/east" (sosa "Platform"), rA "Room145/east" (sosa "hosts") "PCBBoard1",
  tA "Room145/south" (sosa "Sample"), tA "Room145/south" (sosa "FeatureOfInterest"),
  tA "Room145/south" (sosa "Platform"), rA "Room145/south" (sosa "hosts") "PCBBoard2",
  tA "Room245" (sosa "FeatureOfInterest"),
  rA "Room245" (ssn "hasProperty") "Room245#temperature", rA "Room245" (ssn "hasProperty") "Room245#humidity",
  rA "Room245" (sosa "hasSample") "Room245/south",
  tA "Room245/south" (sosa "Sample"), tA "Room245/south" (sosa "FeatureOfInterest"),
  tA "Room245/south" (sosa "Platform"), rA "Room245/south" (sosa "hosts") "PCBBoard3",
  tA "PCBBoard1" (ssn "System"), tA "PCBBoard1" (sosa "Platform"),
  rA "PCBBoard1" (sosa "hosts") "DHT22/4578", rA "PCBBoard1" (ssn "hasSubSystem") "DHT22/4578",
  tA "DHT22/4578" (ssn "System"), rA "DHT22/4578" (sosa "isHostedBy") "PCBBoard1",
  tA "PCBBoard2" (ssn "System"), tA "PCBBoard2" (sosa "Platform"),
  rA "PCBBoard2" (sosa "hosts") "DHT22/4578", rA "PCBBoard2" (ssn "hasSubSystem") "DHT22/4578",
  tA "DHT22/4579" (ssn "System"), rA "DHT22/4579" (sosa "isHostedBy") "PCBBoard2",
  tA "PCBBoard3" (ssn "System"), tA "PCBBoard3" (sosa "Platform"),
  rA "PCBBoard3" (sosa "hosts") "DHT22/4578", rA "PCBBoard3" (ssn "hasSubSystem") "DHT22/4578",
  tA "DHT22/4580" (ssn "System"), rA "DHT22/4580" (sosa "isHostedBy") "PCBBoard3",
  tA "Room245Deployment" (ssn "Deployment"),
  rA "Room245Deployment" (ssn "deployedOnPlatform") "Room245/south",
  rA "Room245Deployment" (ssn "deployedSystem") "PCBBoard3",
  rA "Room245Deployment" (ssn "forProperty") "Room245#temperature",
  rA "Room245Deployment" (ssn "forProperty") "Room245#humidity",
  tA "Room145Deployment" (ssn "Deployment"),
  rA "Room145Deployment" (ssn "deployedOnPlatform") "Room245/east",
  rA "Room145Deployment" (ssn "deployedOnPlatform") "Room245/south",
  rA "Room145Deployment" (ssn "deployedSystem") "PCBBoard1",
  rA "Room145Deployment" (ssn "deployedSystem") "PCBBoard2",
  rA "Room145Deployment" (ssn "forProperty") "Room145#temperature",
  rA "Room145Deployment" (ssn "forProperty") "Room145#humidity" ]

/-! ## B.11 IP68 Smart Sensor (Example 25) -/

def ex25 : List Fact := [
  tA "Air" (sosa "FeatureOfInterest"),
  tA "IP68#operatingRange" (ssnS "OperatingRange"), tA "IP68#operatingRange" (ssn "Property"),
  rA "IP68#operatingRange" (ssnS "inCondition") "IP68#normalOperatingCondition",
  tA "IP68#normalOperatingCondition" (ssnS "Condition"),
  tA "IP68#systemCapability" (ssn "Property"), tA "IP68#systemCapability" (ssnS "SystemCapability"),
  rA "IP68#systemCapability" (ssnS "hasSystemProperty") "IP68#RFSensitivity",
  rA "IP68#systemCapability" (ssnS "hasSystemProperty") "IP68#TemperatureAccuracy",
  rA "IP68#systemCapability" (ssnS "inCondition") "IP68#normalOperatingCondition",
  tA "IP68#RFSensitivity" (ssn "Property"), tA "IP68#RFSensitivity" (ssnS "Sensitivity"),
  tA "IP68#TemperatureAccuracy" (ssn "Property"), tA "IP68#TemperatureAccuracy" (ssnS "Accuracy"),
  rA "IP68#TemperatureAccuracy" (ssn "forProperty") "Air#temperature",
  tA "Air?lat" (sosa "Sample"), rA "Air?lat" (sosa "isSampleOf") "Air",
  rA "Air?lat" (ssn "hasProperty") "Air#temperature",
  tA "Air#temperature" (ssn "Property"), tA "Air#temperature" (sosa "ObservableProperty"),
  rA "Air#temperature" (ssn "isPropertyOf") "Air?lat",
  tA "Sensor/SL-T-P1" (sosa "Sensor"),
  rA "Sensor/SL-T-P1" (ssn "implements") "IP68#temperatureSensingProcedure",
  rA "Sensor/SL-T-P1" (ssn "implements") "IP68#batterySensingProcedure",
  rA "Sensor/SL-T-P1" (ssn "observes") "Sensor/SL-T-P1#battery",
  rA "Sensor/SL-T-P1" (ssn "observes") "Air#temperature",
  tA "Deployment/SL-T-P1" (ssn "Deployment"), rA "Deployment/SL-T-P1" (ssn "deployedSystem") "Sensor/SL-T-P1",
  rA "Deployment/SL-T-P1" (ssn "deployedOnPlatform") "Tree/1",
  tA "Observation/5872357#temperature" (sosa "Observation"),
  dA "Observation/5872357#temperature" (sosa "hasSimpleResult") "64.5244681928429 Cel",
  rA "Observation/5872357#temperature" (sosa "madeBySensor") "Sensor/SL-T-P1",
  rA "Observation/5872357#temperature" (sosa "hasFeatureOfInterest") "Air?lat",
  rA "Observation/5872357#temperature" (sosa "observedProperty") "Air#temperature",
  dA "Observation/5872357#temperature" (sosa "resultTime") "2017-06-20T21:49:18+00:00",
  tA "Observation/5872357#battery" (sosa "Observation"),
  dA "Observation/5872357#battery" (sosa "hasSimpleResult") "73.2 %",
  rA "Observation/5872357#battery" (sosa "madeBySensor") "Sensor/SL-T-P1",
  rA "Observation/5872357#battery" (sosa "hasFeatureOfInterest") "Sensor/SL-T-P1",
  rA "Observation/5872357#battery" (sosa "observedProperty") "Sensor/SL-T-P1#battery",
  dA "Observation/5872357#battery" (sosa "resultTime") "2017-06-20T21:49:18+00:00" ]

end Owl2Verify.SemWeb.Full.SosaSsn
