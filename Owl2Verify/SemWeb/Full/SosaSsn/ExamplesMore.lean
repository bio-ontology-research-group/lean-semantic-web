import Owl2Verify.SemWeb.Full.SosaSsn.ExampleData

/-!
# SOSA / SSN full translation, part 12: the remaining examples, the errata corrections of the
# examples, and the "should" conditions of 4.3.2.3 and 4.4.2.3 (completion pass, December 2026)

Examples 1 to 3 (Section 7.3) and the SOSA-only variants 11, 13, 15, 18, 20, 22, 24 of
Appendix B, transcribed with the conventions of `ExampleData` (only triples whose predicate or
class is SOSA/SSN, plus the `rdf:type` of result nodes; blank nodes `_b1`, ...; lexical forms only).
Printed defects are kept: Examples 1 and 2 use `rdfs:comment` without declaring the `rdfs:` prefix
(comments are not transcribed); Examples 13 and 15 use `ssn:Property` without declaring the `ssn:`
prefix (transcribed with the SSN namespace intended); Example 22 has a statement-ending `.` before
`rdfs:comment` (the comment is not transcribed); Example 24 uses `sosa:hasProperty`.
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

set_option maxRecDepth 200000

def qudtN (l : String) : Nm := ⟨.qudt, l⟩
def om2N (l : String) : Nm := ⟨.om2, l⟩

/-! ## 7.3 Quantity values (Examples 1 to 3) -/

/-- Example 1 (QUDT 1.1 result). -/
def ex1 : List Fact := [
  tA "Observation/234534" (sosa "Observation"),
  rA "Observation/234534" (sosa "hasFeatureOfInterest") "apartment/134",
  rA "Observation/234534" (sosa "hasResult") "_b1", tA "_b1" (qudtN "QuantityValue"),
  tA "Observation/83985" (sosa "Observation"),
  rA "Observation/83985" (sosa "hasFeatureOfInterest") "apartment/134",
  rA "Observation/83985" (sosa "hasResult") "_b2", tA "_b2" (qudtN "QuantityValue") ]

/-- Example 2 (OM 2 result). -/
def ex2 : List Fact := [
  tA "Observation/234534" (sosa "Observation"),
  rA "Observation/234534" (sosa "hasFeatureOfInterest") "apartment/134",
  rA "Observation/234534" (sosa "hasResult") "_b1", tA "_b1" (om2N "Measure"),
  tA "Observation/83985" (sosa "Observation"),
  rA "Observation/83985" (sosa "hasFeatureOfInterest") "apartment/134",
  rA "Observation/83985" (sosa "hasResult") "_b2", tA "_b2" (om2N "Point") ]

/-- Example 3 (custom datatype literal). -/
def ex3 : List Fact := [
  tA "observation/123" (sosa "Observation"),
  dA "observation/123" (sosa "hasSimpleResult") "12.4 m" ]

/-- 7.3: "With QUDT 1.1, a sosa:Result would be a qudt:QuantityValue.  With OM 2, a sosa:Result
would be a om:Measure or om:Point."  The bridging axioms this sentence suggests (a parameter: the
document states no such axiom). -/
def quantityBridge : List Ax :=
  [scn (qudtN "QuantityValue") (sosa "Result"), scn (om2N "Measure") (sosa "Result"),
   scn (om2N "Point") (sosa "Result")]

/-! ## Appendix B: SOSA-only variants -/

/-- Example 11 (SOSA-only view of apartment 134), as printed (`sosa:actuationMadeBy` and
`sosa:hasSimplResult` as in Example 10). -/
def ex11 : List Fact := [
  tA "Observation/235714" (sosa "Observation"),
  rA "Observation/235714" (sosa "observedProperty") "apartment/134/electricConsumption",
  rA "Observation/235714" (sosa "madeBySensor") "sensor/926",
  rA "Observation/235714" (sosa "hasResult") "_b1", tA "_b1" (qudtN "QuantityValue"),
  rA "Observation/235714" (sosa "phenomenonTime") "_b2", tA "_b2" (timeN "Interval"),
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
  tA "window" (sosa "FeatureOfInterest"),
  tA "window/104#state" (sosa "ActuatableProperty"), rA "window/104#state" (sosa "isActedOnBy") "actuation/188",
  tA "windowCloser/987" (sosa "Actuator"), rA "windowCloser/987" (sosa "madeActuation") "actuation/188",
  tA "actuation/188" (sosa "Actuation"), rA "actuation/188" (sosa "actsOnProperty") "window/104#state",
  rA "actuation/188" (sosa "actuationMadeBy") "windowCloser/987",
  dA "actuation/188" (sosa "hasSimplResult") "true",
  dA "actuation/188" (sosa "resultTime") "2017-04-18T17:24:00+02:00" ]

/-- Errata 5 and 9 applied to a printed example: `sosa:actuationMadeBy` becomes
`sosa:madeByActuator`, `sosa:hasSimplResult` becomes `sosa:hasSimpleResult`. -/
def fixErrata59 (F : List Fact) : List Fact := F.map fun
  | .rl a p b => .rl a (if p == sosa "actuationMadeBy" then sosa "madeByActuator" else p) b
  | .dv a p v => .dv a (if p == sosa "hasSimplResult" then sosa "hasSimpleResult" else p) v
  | f => f

/-- Example 13 (SOSA-only view of the tree heights); it uses `ssn:Property` although it declares
no `ssn:` prefix. -/
def ex13 : List Fact := [
  tA "rangefinder/30" (sosa "Sensor"),
  tA "observation/1087" (sosa "Observation"),
  rA "observation/1087" (sosa "hasFeatureOfInterest") "tree/124",
  rA "observation/1087" (sosa "observedProperty") "tree/124/height",
  rA "observation/1087" (sosa "madeBySensor") "rangefinder/30",
  rA "observation/1087" (sosa "hasResult") "_b1",
  tA "tree/124" (sosa "FeatureOfInterest"),
  tA "tree/124#height" (sosa "ObservableProperty"), tA "tree/124#height" (ssn "Property"),
  tA "observation/1088" (sosa "Observation"),
  rA "observation/1088" (sosa "hasFeatureOfInterest") "tree/125",
  rA "observation/1088" (sosa "observedProperty") "tree/125/height",
  rA "observation/1088" (sosa "madeBySensor") "rangefinder/30",
  rA "observation/1088" (sosa "hasResult") "_b2",
  tA "tree/125" (sosa "FeatureOfInterest"),
  tA "tree/125#height" (sosa "ObservableProperty"), tA "tree/125#height" (ssn "Property") ]

/-- Example 15 (SOSA-only view of the seismograph); `ssn:Property` without the `ssn:` prefix. -/
def ex15 : List Fact := [
  tA "earth" (sosa "FeatureOfInterest"),
  tA "VCAB-DP1-BP-40" (sosa "Sensor"),
  rA "VCAB-DP1-BP-40" (sosa "observes") "VCAB-DP1-BP-40#groundDisplacementSpeed",
  tA "VCAB-DP1-BP-40#location" (sosa "FeatureOfInterest"),
  rA "VCAB-DP1-BP-40#location" (sosa "isSampleOf") "earth",
  tA "VCAB-DP1-BP-40#groundDisplacementSpeed" (sosa "ObservableProperty"),
  tA "VCAB-DP1-BP-40#groundDisplacementSpeed" (ssn "Property"),
  rA "VCAB-DP1-BP-40#groundDisplacementSpeed" (sosa "isObservedBy") "VCAB-DP1-BP-40",
  tA "VCAB-DP1-BP-40?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "Observation"),
  rA "VCAB-DP1-BP-40?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "madeBySensor") "VCAB-DP1-BP-40",
  rA "VCAB-DP1-BP-40?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "hasFeatureOfInterest") "VCAB-DP1-BP-40#location",
  rA "VCAB-DP1-BP-40?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "observedProperty") "VCAB-DP1-BP-40#groundDisplacementSpeed",
  rA "VCAB-DP1-BP-40?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "hasResult") "_b1",
  tA "_b1" (qudtN "QuantityValue"),
  dA "VCAB-DP1-BP-40?t=2017-04-18T08%3A23%3A00-07%3A00" (sosa "resultTime") "2017-04-18T08:23:00-07:00" ]

/-- Example 18 (SOSA-only view of the wind sensor). -/
def ex18 : List Fact := [
  tA "windSensor/14" (sosa "Sensor"), rA "windSensor/14" (sosa "observes") "location/4687#windSpeed",
  rA "windSensor/14" (sosa "madeObservation") "observation/147",
  rA "windSensor/14" (sosa "madeObservation") "observation/148",
  tA "observation/147" (sosa "Observation"),
  rA "observation/147" (sosa "observedProperty") "location/4687#windSpeed",
  rA "observation/147" (sosa "madeBySensor") "windSensor/14",
  dA "observation/147" (sosa "resultTime") "2017-04-12T12:00:00Z",
  dA "observation/147" (sosa "hasSimpleResult") "47 km/h",
  tA "observation/148" (sosa "Observation"),
  rA "observation/148" (sosa "observedProperty") "location/4687#windSpeed",
  rA "observation/148" (sosa "madeBySensor") "windSensor/14",
  dA "observation/148" (sosa "resultTime") "2017-04-12T12:01:00Z",
  dA "observation/148" (sosa "hasSimpleResult") "43 km/h" ]

/-- Example 20 (SOSA-only view of the ice core); the feature of interest is the DBpedia resource
`Antarctic_ice_sheet`. -/
def ex20 : List Fact := [
  tA "http://dbpedia.org/resource/Antarctic_ice_sheet" (sosa "FeatureOfInterest"),
  rA "http://dbpedia.org/resource/Antarctic_ice_sheet" (sosa "hasSample") "iceCore/12",
  rA "http://dbpedia.org/resource/Antarctic_ice_sheet" (sosa "hasSample") "iceCore/13",
  rA "http://dbpedia.org/resource/Antarctic_ice_sheet" (sosa "hasSample") "iceCore/14",
  tA "iceCore/12" (sosa "Sample"),
  rA "iceCore/12" (sosa "isSampleOf") "http://dbpedia.org/resource/Antarctic_ice_sheet",
  rA "iceCore/12" (sosa "isResultOf") "WellDrilling/4578",
  rA "iceCore/12" (sosa "madeBySampler") "thermalDrill/2",
  tA "WellDrilling/4578" (sosa "Sampling"),
  rA "WellDrilling/4578" (sosa "hasResult") "iceCore/12",
  rA "WellDrilling/4578" (sosa "madeBySampler") "thermalDrill/2",
  dA "WellDrilling/4578" (sosa "resultTime") "2017-04-03T11:12:00Z",
  rA "WellDrilling/4578" (sosa "hasFeatureOfInterest") "http://dbpedia.org/resource/Antarctic_ice_sheet",
  tA "iceCore/12#observation" (sosa "Observation"),
  rA "iceCore/12#observation" (sosa "observedProperty") "iceCore/12#CO2",
  dA "iceCore/12#observation" (sosa "hasSimpleResult") "240" ]

/-- Example 22 (SOSA-only view of the DHT22 description). -/
def ex22 : List Fact := [
  tA "DHT22#Procedure" (sosa "Procedure"),
  tA "DHT22/4578" (sosa "Platform"),
  tA "DHT22/4578#TemperatureSensor" (sosa "Sensor"),
  rA "DHT22/4578#TemperatureSensor" (sosa "isHostedBy") "DHT22/4578",
  tA "observation/1087" (sosa "Observation"),
  rA "observation/1087" (sosa "madeBySensor") "DHT22/4578#TemperatureSensor",
  rA "observation/1087" (sosa "usedProcedure") "DHT22#Procedure" ]

/-- Example 24 (SOSA-only view of the DHT22 deployment), as printed: `sosa:hasProperty` (SOSA has
no such term; SSN has `ssn:hasProperty`) and the boards 2 and 3 hosting `DHT22/4578` as in
Example 23. -/
def ex24 : List Fact := [
  tA "Room145" (sosa "FeatureOfInterest"),
  rA "Room145" (sosa "hasSample") "Room145/east", rA "Room145" (sosa "hasSample") "Room145/south",
  tA "Room145/east" (sosa "Sample"), tA "Room145/east" (sosa "FeatureOfInterest"),
  tA "Room145/east" (sosa "Platform"), rA "Room145/east" (sosa "hosts") "PCBBoard1",
  tA "Room145/south" (sosa "Sample"), tA "Room145/south" (sosa "FeatureOfInterest"),
  tA "Room145/south" (sosa "Platform"), rA "Room145/south" (sosa "hosts") "PCBBoard2",
  tA "Room245" (sosa "FeatureOfInterest"),
  rA "Room245" (sosa "hasProperty") "Room245#temperature", rA "Room245" (sosa "hasProperty") "Room245#humidity",
  rA "Room245" (sosa "hasSample") "Room245/south",
  tA "Room245/south" (sosa "Sample"), tA "Room245/south" (sosa "FeatureOfInterest"),
  tA "Room245/south" (sosa "Platform"), rA "Room245/south" (sosa "hosts") "PCBBoard3",
  tA "PCBBoard1" (sosa "Platform"), rA "PCBBoard1" (sosa "hosts") "DHT22/4578",
  tA "DHT22/4578" (sosa "Platform"), rA "DHT22/4578" (sosa "isHostedBy") "PCBBoard1",
  tA "PCBBoard2" (sosa "Platform"), rA "PCBBoard2" (sosa "hosts") "DHT22/4578",
  tA "DHT22/4579" (sosa "Platform"), rA "DHT22/4579" (sosa "isHostedBy") "PCBBoard2",
  tA "PCBBoard3" (sosa "Platform"), rA "PCBBoard3" (sosa "hosts") "DHT22/4578",
  tA "DHT22/4580" (sosa "Platform"), rA "DHT22/4580" (sosa "isHostedBy") "PCBBoard3" ]

/-- Errata entry 2 applied to Example 23: `<PCBBoard2>` hosts and has as subsystem `<DHT22/4579>`,
`<PCBBoard3>` hosts and has as subsystem `<DHT22/4580>`. -/
def ex23fixed : List Fact := ex23.map fun
  | .rl a p b =>
    if a == ind "PCBBoard2" && b == ind "DHT22/4578" then .rl a p (ind "DHT22/4579")
    else if a == ind "PCBBoard3" && b == ind "DHT22/4578" then .rl a p (ind "DHT22/4580")
    else .rl a p b
  | f => f

/-! ## The "should" conditions of 4.3.2.3 and 4.4.2.3 -/

/-- 4.3.2.3 `sosa:observedProperty`: "The ObservableProperty should be a property of the
FeatureOfInterest (linked by hasFeatureOfInterest) of this Observation."  As a condition on an
interpretation (a recommendation: data may or may not satisfy it). -/
def ObservedPropertyOfFeature (I : Interp) : Prop :=
  ∀ o p f, I.rel (sosa "observedProperty") o p → I.rel (sosa "hasFeatureOfInterest") o f →
    I.rel (ssn "hasProperty") f p

/-- 4.4.2.3 `sosa:actsOnProperty`: "Relation between an Actuation and the property of a
FeatureOfInterest it is acting upon", read with the feature linked by `hasFeatureOfInterest`. -/
def ActsOnPropertyOfFeature (I : Interp) : Prop :=
  ∀ a p f, I.rel (sosa "actsOnProperty") a p → I.rel (sosa "hasFeatureOfInterest") a f →
    I.rel (ssn "hasProperty") f p

/-- The interpretation of a set of facts as a graph (Herbrand style): individuals are names, a
property holds exactly where a fact says so. -/
def graphI (F : List Fact) : Interp where
  Δ := Nm
  DV := String
  cls := fun c a => Fact.ty a c ∈ F
  rel := fun p a b => Fact.rl a p b ∈ F
  drel := fun p a v => Fact.dv a p v ∈ F
  dtype := fun _ _ => True
  ind := id
  lit := id

theorem mem_edges_nm (F : List Fact) (n a b : Nm) :
    (a, b) ∈ edges F (.nm n) ↔ Fact.rl a n b ∈ F := by
  simp only [edges, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, h⟩
    cases f with
    | rl x p y =>
      simp only at h
      by_cases hp : p = n
      · subst hp; simp at h; obtain ⟨rfl, rfl⟩ := h; exact hf
      · simp [hp] at h
    | ty => simp at h
    | dv => simp at h
  · intro h; exact ⟨_, h, by simp⟩

theorem mem_succs_nm (F : List Fact) (n a b : Nm) :
    b ∈ succs F (.nm n) a ↔ Fact.rl a n b ∈ F := by
  simp only [succs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, h⟩
    by_cases hx : x = a
    · subst hx; simp at h; subst h; exact (mem_edges_nm F n x y).mp hxy
    · simp [hx] at h
  · intro h; exact ⟨(a, b), (mem_edges_nm F n a b).mpr h, by simp⟩

/-- The check `propertyNotOfFeature` of `Engine` is complete for the condition of 4.3.2.3: every
violation of `ObservedPropertyOfFeature` in the graph of the facts is reported. -/
theorem propertyNotOfFeature_complete (F : List Fact) (o p f : Nm)
    (h1 : Fact.rl o (sosa "observedProperty") p ∈ F)
    (h2 : Fact.rl o (sosa "hasFeatureOfInterest") f ∈ F)
    (h3 : Fact.rl f (ssn "hasProperty") p ∉ F) :
    (o, f, p) ∈ propertyNotOfFeature F := by
  unfold propertyNotOfFeature
  rw [List.mem_eraseDups, List.mem_flatMap]
  refine ⟨_, h1, ?_⟩
  simp only [show (sosa "observedProperty" == sosa "observedProperty") = true from by decide,
    Bool.true_or, ite_true, List.mem_filterMap]
  refine ⟨f, (mem_succs_nm F _ o f).mpr h2, ?_⟩
  simp
  exact fun h => h3 ((mem_succs_nm F _ f p).mp h)

/-- Conversely, if the check reports nothing, the graph of the facts satisfies 4.3.2.3. -/
theorem observedPropertyOfFeature_of_check (F : List Fact) (h : propertyNotOfFeature F = []) :
    ObservedPropertyOfFeature (graphI F) := by
  intro o p f h1 h2
  show Fact.rl f (ssn "hasProperty") p ∈ F
  by_cases h3 : Fact.rl f (ssn "hasProperty") p ∈ F
  · exact h3
  · have := propertyNotOfFeature_complete F o p f h1 h2 h3
    rw [h] at this
    exact absurd this List.not_mem_nil

/-! ## Checks on the new examples (expected values from the document and the errata) -/

/-- Examples 1 and 2: every SOSA term exists; the result nodes are typed with QUDT / OM classes
only, so against SOSA alone each `hasResult` is a range-annotation note (Range Includes
`sosa:Result`, `sosa:Sample`, 4.7.2.2): 2 notes per example; with the bridging axioms of 7.3 there
is none. -/
theorem ex1_ex2_checks :
    (report coreAxs ex1).unknown = [] ∧ (report coreAxs ex2).unknown = [] ∧
    (report coreAxs ex1).informal.length = 2 ∧ (report coreAxs ex2).informal.length = 2 ∧
    (report (coreAxs ++ quantityBridge) ex1).informal = [] ∧
    (report (coreAxs ++ quantityBridge) ex2).informal = [] := by decide +kernel

/-- Example 3: no unknown term, no annotation note. -/
theorem ex3_clean : (report coreAxs ex3).unknown = [] ∧ (report coreAxs ex3).informal = [] := by
  decide +kernel

/-- Examples 10 and 11 as printed use the two non-existent terms of errata 5 and 9; with the
errata applied there is no unknown term. -/
theorem ex10_ex11_errata_5_9 :
    (report coreAxs ex11).unknown = [sosa "actuationMadeBy", sosa "hasSimplResult"] ∧
    (report coreAxs (fixErrata59 ex11)).unknown = [] ∧
    (report fullAxs (fixErrata59 ex10)).unknown = [] := by decide +kernel

/-- Examples 13 and 15 are the "core SOSA terms" views, but use the SSN term `ssn:Property`: it is
unknown to SOSA alone, known with SSN. -/
theorem ex13_ex15_use_ssn_term :
    (report coreAxs ex13).unknown = [ssn "Property"] ∧ (report coreAxs ex15).unknown = [ssn "Property"] ∧
    (report fullAxs ex13).unknown = [] ∧ (report fullAxs ex15).unknown = [] := by decide +kernel

/-- Examples 18, 20 and 22 use SOSA terms only. -/
theorem ex18_ex20_ex22_known :
    (report coreAxs ex18).unknown = [] ∧ (report coreAxs ex20).unknown = [] ∧
    (report coreAxs ex22).unknown = [] := by decide +kernel

/-- Example 24 uses `sosa:hasProperty`, which neither SOSA nor SSN defines. -/
theorem ex24_unknown_hasProperty :
    (report coreAxs ex24).unknown = [sosa "hasProperty"] ∧
    (report fullAxs ex24).unknown = [sosa "hasProperty"] := by decide +kernel

/-- Errata entry 2: after the correction each of the three sensors is hosted by exactly one board
(as printed, `PCBBoard1`, `PCBBoard2` and `PCBBoard3` all host `DHT22/4578`). -/
theorem ex23_errata2 :
    (succs (closureF fullAxs 6 ex23) (.nm (sosa "isHostedBy")) (ind "DHT22/4578")).eraseDups.length = 3 ∧
    (succs (closureF fullAxs 6 ex23fixed) (.nm (sosa "isHostedBy")) (ind "DHT22/4578")).eraseDups = [ind "PCBBoard1"] ∧
    (succs (closureF fullAxs 6 ex23fixed) (.nm (sosa "isHostedBy")) (ind "DHT22/4579")).eraseDups = [ind "PCBBoard2"] ∧
    (succs (closureF fullAxs 6 ex23fixed) (.nm (sosa "isHostedBy")) (ind "DHT22/4580")).eraseDups = [ind "PCBBoard3"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SosaSsn
