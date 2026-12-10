import Owl2Verify.SemWeb.Full.SosaSsn.ExampleData

/-!
# SOSA / SSN full translation, part 9: the worked examples typed against the axioms

`report` closes the facts of an example under the axioms (sound by `closureF_sound`) and then
compares.  The results are stated as theorems; every count is a property of the facts as printed in
the document.  "informal" means a violation of the `domainIncludes`/`rangeIncludes` annotations
(which have no logical force); "unknown" means a term in a SOSA, SSN or System Capabilities
namespace that the ontologies do not declare; "forced" means two names that the axioms force to
denote the same individual (`EXACTLY 1`, functional, inverse functional); "notOfFeature" means an
observation whose observed property is not `ssn:hasProperty` of its feature of interest, which the
prose of 4.3.2.3 says it should be (the open-world data simply omit the triple).
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

set_option maxRecDepth 200000

/-- Section 7.4: Examples 4 and 5 are each fine alone; Section 7.4 says merging them makes the
generic `ex:Temperature` and the two office-specific properties "the same": the axioms do force this,
through `sosa:Observation ⊑ EXACTLY 1 sosa:observedProperty` (each of the two observations has one
observed property, and both observed properties of an office are asserted) -- 2 forced equalities. -/
theorem ex4_alone_no_equalities : (report fullAxs ex4).forced = [] := by decide +kernel
theorem ex5_alone_no_equalities : (report fullAxs ex5).forced = [] := by decide +kernel
theorem ex4_ex5_merged_equalities : (report fullAxs (ex4 ++ ex5)).forced.length = 2 := by decide +kernel

/-- Section 7.5: the same for Examples 6 and 7 (`ex:TemperatureSensor` collapses with
`TemperatureSensor/1` and `/2` by `EXACTLY 1 madeBySensor`). -/
theorem ex6_ex7_merged_equalities : (report fullAxs (ex6 ++ ex7)).forced.length = 2 := by decide +kernel
theorem ex6_alone_no_equalities : (report fullAxs ex6).forced = [] := by decide +kernel
theorem ex7_alone_no_equalities : (report fullAxs ex7).forced = [] := by decide +kernel

/-- Example 8 uses only SOSA.  Typed against SOSA alone, `hasResult` has a range-annotation
violation (the blank-node result is typed `qudt:QuantityValue`, not `sosa:Result`); with SSN the
engine infers nothing wrong because `sosa:Result` is not disjoint from it. -/
theorem ex8_core_one_informal_violation : (report coreAxs ex8).informal.length = 1 := by decide +kernel
theorem ex8_full_no_informal_violation : (report fullAxs ex8).informal = [] := by decide +kernel
theorem ex8_no_unknown_terms : (report fullAxs ex8).unknown = [] := by decide +kernel

/-- Example 9 as printed uses `http://www.w3.org/ns/sosa#`: all 17 distinct terms are unknown to SOSA. -/
theorem ex9_printed_17_unknown_terms : (report coreAxs ex9).unknown.length = 17 := by decide +kernel
/-- With the namespace repaired the example has no unknown term; then the observation's property
`RelativeHumidity` is not asserted a property of its feature of interest (open world). -/
theorem ex9_repaired_no_unknown : (report coreAxs ex9fixed).unknown = [] := by decide +kernel
theorem ex9_repaired_property_gap : (report coreAxs ex9fixed).notOfFeature.length = 1 := by decide +kernel

/-- Example 10: the two terms `sosa:actuationMadeBy` and `sosa:hasSimplResult` do not exist
(errata entries 5 and 9). -/
theorem ex10_two_unknown_terms : (report fullAxs ex10).unknown.length = 2 := by decide +kernel

/-- Example 12: the observed property of each observation (`tree/124/height`, slash) is not the
`ssn:hasProperty` of its feature of interest (`tree/124#height`, hash): 2 gaps. -/
theorem ex12_slash_hash_mismatch : (report fullAxs ex12).notOfFeature.length = 2 := by decide +kernel

/-- Examples 14, 16, 17, 19, 21: no violation of annotations, no unknown term, no forced equality. -/
theorem ex14_clean :
    (report fullAxs ex14).informal = [] ∧ (report fullAxs ex14).unknown = [] ∧ (report fullAxs ex14).forced = [] := by
  decide +kernel
theorem ex16_clean :
    (report fullAxs ex16).informal = [] ∧ (report fullAxs ex16).unknown = [] ∧ (report fullAxs ex16).forced = [] := by
  decide +kernel
theorem ex17_clean :
    (report fullAxs ex17).informal = [] ∧ (report fullAxs ex17).unknown = [] ∧ (report fullAxs ex17).forced = [] := by
  decide +kernel
theorem ex19_clean :
    (report fullAxs ex19).informal = [] ∧ (report fullAxs ex19).unknown = [] ∧ (report fullAxs ex19).forced = [] := by
  decide +kernel
theorem ex21_clean :
    (report fullAxs ex21).informal = [] ∧ (report fullAxs ex21).unknown = [] ∧ (report fullAxs ex21).forced = [] := by
  decide +kernel

/-- Example 23 as printed: the `hosts` chain makes `DHT22/4578` hosted by three boards and the
engine reports 4 annotation violations (the individuals `DHT22/4578..4580` are typed `ssn:System`
only, while `sosa:isHostedBy` has domain annotation `sosa:Platform`-side classes). -/
theorem ex23_four_informal_violations : (report fullAxs ex23).informal.length = 4 := by decide +kernel

/-- Example 25: `ssn:observes` is used but SSN has only `sosa:observes`; and the battery observation
has feature of interest the sensor itself, whose property `#battery` is not asserted via hasProperty. -/
theorem ex25_unknown_observes : (report fullAxs ex25).unknown = [ssn "observes"] := by decide +kernel
theorem ex25_property_gap : (report fullAxs ex25).notOfFeature.length = 1 := by decide +kernel

end Owl2Verify.SemWeb.Full.SosaSsn
