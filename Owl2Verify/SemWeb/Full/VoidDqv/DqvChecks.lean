import Owl2Verify.SemWeb.Full.VoidDqv.Dqv
import Owl2Verify.SemWeb.Full.VoidDqv.Void

/-!
  Owl2Verify.SemWeb.Full.VoidDqv.DqvChecks
  The examples of the DQV document (sections 5-7, appendices D and E) checked against domains and
  ranges, against the prose constraints of `Dqv`, and the Data Cube constraint of appendix E.
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv.Dqv

open Owl2Verify.SemWeb.Full.VoidDqv

/-- 6.9: the datatype `xsd:interger` (twice) is not an XML Schema datatype. -/
theorem ex6_9b_interger :
    unknownExpectedDatatypes basicDatatypes dqvEx_6_9b = [.iri "xsd:interger", .iri "xsd:interger"] := by
  decide +kernel

/-- 6.10: the metric is put in dimension `:completeness`, while the dimension the example defines
    next to it is `:completenessGain` (which then has no metric). -/
theorem ex6_10b_dimension :
    Graph.objs dqvEx_6_10b (.iri ":importingForPropertyPercentage") "dqv:inDimension" = [.iri ":completeness"] ∧
    dimensionsWithoutMetric dqvEx_6_10b (closureNoDR dqvAll dqvEx_6_10b) = [.iri ":completenessGain"] := by
  decide +kernel

/-- 6.9: the first measurement measures `:numOfConceptsWithMissingValues`, which no example
    defines (6.9 defines `:numOfConceptsWithLabelConflicts`). -/
theorem ex6_9_undefined_metric :
    Graph.objs dqvEx_6_9c (.iri ":measurement1") "dqv:isMeasurementOf" = [.iri ":numOfConceptsWithMissingValues"] ∧
    (dqvExamples.any fun e => e.2.isA (.iri ":numOfConceptsWithMissingValues") "dqv:Metric") = false := by
  decide +kernel

/-- 6.9: through the inverse of `dqv:hasQualityMeasurement`, the measurements of
    `:myDatasetDistribution` are computed on it, and also (as stated) on `:myControlledVocabulary`:
    two `dqv:computedOn` values each (the document's cardinality rows for `dqv:computedOn` are
    commented out, so this is not a violation). -/
theorem ex6_9c_two_computedOn :
    (Graph.dedup ((closure dqvAll dqvEx_6_9c).objs (.iri ":measurement1") "dqv:computedOn")).length = 2 := by
  decide +kernel

/-- 6.13: the precision measurements state no `dqv:computedOn`; the inverse of
    `dqv:hasQualityMeasurement` (4.13) supplies it. -/
theorem ex6_13_computedOn_by_inverse :
    GraphEntails dqvAll dqvEx_6_13a ⟨.iri ":myDatasetPrecision", "dqv:computedOn", .iri ":myDataset"⟩ := by
  have h : (⟨.iri ":myDatasetPrecision", "dqv:computedOn", .iri ":myDataset"⟩ : Triple) ∈
      closure dqvAll dqvEx_6_13a := by decide +kernel
  exact closure_sound _ _ _ h

/-- 6.10 against VoID 5.1: the linkset has `void:subjectsTarget` and `void:objectsTarget` only;
    through the sub-property axioms of the VoID file it has exactly two distinct targets, as VoID
    requires. -/
theorem ex6_10a_void_targets :
    Void.targetViolations (closureNoDR (dqvAll ++ Void.voidFile) dqvEx_6_10a) = [] ∧
    Void.atMostOneViolations (closureNoDR (dqvAll ++ Void.voidFile) dqvEx_6_10a) = [] := by
  decide +kernel

/-- 6.2: the container of the quality statements is typed `dqv:QualityMetadata`, which the file
    makes an `rdfg:Graph`, and its content is the named graph of the TriG example. -/
theorem ex6_2_container :
    (closure dqvAll dqvEx_6_2).isA (.iri ":myQualityMetadata") "rdfg:Graph" = true ∧
    dqvEx_6_2_graph.length = 2 := by
  decide +kernel

/-- D.2: the class `dqv:Measurement` used there is not a DQV term (the class is
    `dqv:QualityMeasurement`). -/
theorem exD_2_undeclared :
    (dqvEx_D_2b.filter fun t => t.o == .iri "dqv:Measurement").length = 1 ∧
    (dqvFile.classes.contains "dqv:Measurement") = false := by
  decide +kernel

/-! ## Appendix E: Data Cube integrity constraint IC-12 -/

/-- Dimensions of a data structure definition: objects of `qb:dimension` of its components. -/
def dsdDimensions (g : Graph) (dsd : Term) : List IRI :=
  (g.objs dsd "qb:component").flatMap fun c => (g.objs c "qb:dimension").filterMap fun d =>
    match d with
    | .iri p => some p
    | _ => none

/-- Unordered pairs of distinct positions of a list. -/
def pairs {β : Type} : List β → List (β × β)
  | [] => []
  | a :: r => r.map (fun b => (a, b)) ++ pairs r

/-- E, quoting RDF Data Cube: "no two qb:Observations in the same qb:DataSet may have the same
    value for all dimensions".  Returns the pairs of distinct observations of `ds` that agree on
    every dimension. -/
def ic12 (g : Graph) (ds : Term) (dims : List IRI) : List (Term × Term) :=
  (pairs (Graph.dedup (g.subjs "qb:dataSet" ds))).filter fun (a, b) =>
    dims.all fun d => g.objs a d == g.objs b d

/-- The four measurements of 6.10 put into the quality measurement dataset of E (E links six
    measurements with names that 6.10 does not define, see the coverage file; the four of 6.10
    are linked here instead). -/
def linkedMeasurements : Graph :=
  dqvEx_6_10d ++ dqvEx_E_a ++
  ([":measurement_exactMatchAltLabelIt", ":measurement_exactMatchAltLabelEn",
    ":measurement_exactMatchPrefLabelIt", ":measurement_exactMatchPrefLabelEn"].map fun m =>
    ⟨.iri m, "qb:dataSet", .iri ":linksetQualityMeasurements"⟩)

/-- E: "it is not allowed to have two distinct measurements for the same metric, resource and
    date.  Metrics depending on parameters such as the ones from Section 6.10 shall be used with
    extra care": with the structure of E (dimensions metric, resource, date) the four
    measurements of 6.10 pairwise violate IC-12 (6 pairs); with the structure extended by the two
    parameter dimensions (first option of E) none does. -/
theorem appendixE_ic12 :
    dsdDimensions dqvEx_E_a (.iri "ex:dsd") = ["dqv:isMeasurementOf", "dqv:computedOn", "dcterms:date"] ∧
    (ic12 linkedMeasurements (.iri ":linksetQualityMeasurements")
      (dsdDimensions dqvEx_E_a (.iri "ex:dsd"))).length = 6 ∧
    ic12 linkedMeasurements (.iri ":linksetQualityMeasurements")
      (dsdDimensions (dqvEx_E_a ++ dqvEx_E_c) (.iri "ex:dsd")) = [] := by
  decide +kernel

/-- E links measurement names that the examples of 6.10 do not define. -/
theorem appendixE_names :
    (dqvEx_E_b.map (·.s)).all (fun m => !(dqvEx_6_10d.any fun t => t.s == m)) = true := by
  decide +kernel

/-- 4.1.3 / 4.13-4.15 "generally expected to be used in statements in which subjects [objects]
    are instances of dcat:Dataset or dcat:Distribution", strict reading: a statement is reported
    also when its resource is untyped (`notDatasetOrDistribution` is the open-world reading that
    judges only typed resources).  The open-world findings are among the strict ones. -/
def notDatasetOrDistributionStrict (g : Graph) : List Triple :=
  g.filter fun t =>
    let r := if t.p == "dqv:computedOn" then some t.o
      else if ["dqv:hasQualityMeasurement", "dqv:hasQualityMetadata", "dqv:hasQualityAnnotation"].contains t.p
      then some t.s else none
    match r with
    | some x => !(g.isA x "dcat:Dataset" || g.isA x "dcat:Distribution")
    | none => false

theorem notDatasetOrDistribution_sub_strict (g : Graph) (t : Triple)
    (h : t ∈ notDatasetOrDistribution g) : t ∈ notDatasetOrDistributionStrict g := by
  unfold notDatasetOrDistribution notDatasetOrDistributionStrict at *
  simp only [List.mem_filter] at *
  refine ⟨h.1, ?_⟩
  have := h.2
  split at this <;> simp_all

end Owl2Verify.SemWeb.Full.VoidDqv.Dqv
