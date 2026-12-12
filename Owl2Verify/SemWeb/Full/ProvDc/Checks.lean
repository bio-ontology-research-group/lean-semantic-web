import Owl2Verify.SemWeb.Full.ProvDc.Complex

/-!
  Owl2Verify.SemWeb.Full.ProvDc.Checks

  Validation of the PROV-DC translation against the statements the Note makes: template sizes as
  printed, Example 1 run through the complex mappings (Figure 1), agreement of the complex and the
  direct mappings, the two approaches of Section 2.2 (Figures 1 and 2), the xsd:dateTime
  condition of Section 3.3.2, the cleanup suggestions of Section 3.4 (Figures 3 and 4), the
  inverse mapping of Section 3.6, and the change list of Appendix B.
-/

namespace Owl2Verify.SemWeb.Full.ProvDc

private def pr (t : ProvTerm) : Node := .iri (.prov t)
private def exn (s : String) : Node := .iri (.ex s)

/-! ## Templates as printed -/

/-- Number of triples in each printed CONSTRUCT template, counted in the Note: creator 15,
contributor 15, publisher 19, rightsHolder 19, date 2, created 11, issued 15, modified 15,
dateAccepted 15, dateCopyrighted 11, dateSubmitted 15, replaces 12 (and the derived
isReplacedBy 12). -/
theorem template_sizes :
    complexMappings.map (fun q => q.2.template.length) =
      [15, 15, 19, 19, 2, 11, 15, 15, 15, 11, 15, 12, 12] := by decide

/-- Each complex mapping is triggered by its DC property (its WHERE clause is the single pattern
`?document dct:p ?x`). -/
theorem complex_patterns :
    complexMappings.all (fun (p, q) => match q.pattern with
      | [(.var _, .const (.iri (.dctP p')), .var _)] => p' == p
      | _ => false) = true := by decide

/-- The activity class of each complex mapping. -/
theorem activity_classes :
    complexMappings.map (fun q => activityClass q.2) =
      [some .Create, some .Contribute, some .Publish, some .RightsAssignment, none, some .Create,
       some .Publish, some .Modify, some .Accept, some .Copyright, some .Submit, some .Replace,
       some .Replace] := by decide

/-- Every activity class used by a complex mapping is declared a subclass of prov:Activity in the
refinements of Section 3.2, and every role class used is a subclass of prov:Role. -/
theorem complex_classes_declared :
    [ProvTerm.Create, .Contribute, .Publish, .RightsAssignment, .Modify, .Accept, .Copyright,
      .Submit, .Replace].all
        (fun c => refinements.contains ⟨.prov c, .subClassOf, .prov .Activity⟩) = true ∧
    [ProvTerm.Creator, .Contributor, .Publisher, .RightsHolder].all
        (fun c => refinements.contains ⟨.prov c, .subClassOf, .prov .Role⟩) = true := by decide

/-- Section 3.3: "not all the direct mappings have a complex mapping associated": the Table 4
properties without a complex mapping. -/
theorem table4_without_complex :
    ((table4.filterMap fun a => match a.s with | .dctP p => some p | _ => none).filter
        (fun p => !(complexMappings.any (·.1 == p)))) =
      [.hasFormat, .isFormatOf, .isFormatOf, .references, .source] := by decide

/-- The six date mappings with a generation (3.3.2.2 - 3.3.2.7) use `prov:wasGeneratedAtTime`,
which no PROV file defines, and never the Table 4 target `prov:generatedAtTime` (Observation 8). -/
theorem date_mappings_use_undefined_term :
    [qCreated, qIssued, qModified, qDateAccepted, qDateCopyrighted, qDateSubmitted].all
      (fun q => q.template.any (·.2.1 == P .wasGeneratedAtTime) &&
                !(q.template.any (·.2.1 == P .generatedAtTime))) = true ∧
    ProvTerm.wasGeneratedAtTime.source = .undefined := by decide

/-- Every property of Table 2 is mapped (Tables 4, 6, 8 or a complex mapping) or excluded
(Table 9), except `dct:isReplacedBy`, which is only mentioned by the sentence of Section 3.3.3.1
(Observation 5; `dct:provenance` is mapped by Table 8). -/
theorem properties_accounted :
    DctProp.all.filter (fun p =>
      !(directMappings.any (fun a => a.s == .dctP p || a.o == .dctP p)) &&
      !(complexMappings.any (fun q => q.1 == p && q.1 != .isReplacedBy)) &&
      !(table9.any (·.1 == p))) = [.isReplacedBy] := by decide

/-- No property is both mapped and excluded. -/
theorem mapped_excluded_disjoint :
    table9.all (fun r =>
      !(directMappings.any (fun a => a.s == .dctP r.1 || a.o == .dctP r.1)) &&
      !(complexMappings.any (·.1 == r.1))) = true := by decide

/-! ## Example 1 through the complex mappings -/

/-- dct:creator on Example 1: four solutions, one template copy each, with the shared triple
`?document a prov:Entity` once: 4 * 15 - 3 = 57 triples. -/
theorem example1_creator_size : (qCreator.run example1Graph).length = 57 := by decide +kernel

/-- dct:creator on Example 1, first solution (ex:kai): the Create activity, its association with
the Creator role, and the resulting specialization of the document. -/
theorem example1_creator_kai :
    [(doc, Node.type, pr .Entity), (doc, pr .wasAttributedTo, exn "kai"),
     (exn "kai", Node.type, pr .Agent),
     (.bnode 1 "activity", Node.type, pr .Create),
     (.bnode 1 "activity", pr .wasAssociatedWith, exn "kai"),
     (.bnode 1 "assoc", pr .agent, exn "kai"),
     (.bnode 1 "role", Node.type, pr .Creator),
     (.bnode 1 "resultingEntity", pr .specializationOf, doc),
     (.bnode 1 "resultingEntity", pr .wasGeneratedBy, .bnode 1 "activity"),
     (.bnode 1 "resultingEntity", pr .wasAttributedTo, exn "kai")].all
      (· ∈ qCreator.run example1Graph) = true := by decide +kernel

/-- Figure 1 (dct:publisher of Example 1): "having a publisher implies a "Publish" activity ...,
which is related to the ex:publisher agent. The activity must have taken as input the document to
be published (:_usedEntity, which is a prov:specializationOf the resource we are describing), and
generated the published resource (:_resultingEntity). :_resultingEntity is also a
prov:specializationOf the resource". -/
theorem figure1_publisher :
    [(.bnode 1 "activity", Node.type, pr .Publish),
     (.bnode 1 "activity", pr .wasAssociatedWith, exn "w3c"),
     (.bnode 1 "activity", pr .used, .bnode 1 "usedEntity"),
     (.bnode 1 "usedEntity", pr .specializationOf, doc),
     (.bnode 1 "resultingEntity", pr .wasGeneratedBy, .bnode 1 "activity"),
     (.bnode 1 "resultingEntity", pr .specializationOf, doc)].all
      (· ∈ qPublisher.run example1Graph) = true := by decide +kernel

/-- Section 3.3.3.1 on Example 1: the Replace activity used a specialization of the replaced
document and generated a specialization of the replacement, derived from and alternate of the
old one. -/
theorem example1_replaces :
    [(.bnode 1 "oldEntity", pr .specializationOf, exn "prov-dc-20121211"),
     (.bnode 1 "activity", pr .used, .bnode 1 "oldEntity"),
     (.bnode 1 "newEntity", pr .specializationOf, doc),
     (.bnode 1 "newEntity", pr .wasDerivedFrom, .bnode 1 "oldEntity"),
     (.bnode 1 "newEntity", pr .alternateOf, .bnode 1 "oldEntity")].all
      (· ∈ qReplaces.run example1Graph) = true := by decide +kernel

/-- Section 1.2: "blank nodes are produced for each DC statement": all complex mappings applied
to Example 1 give one activity per provenance statement (4 creators, publisher, created, issued,
replaces: 8). -/
theorem example1_one_activity_per_statement :
    ((runAll (complexMappings.map (·.2)) example1Graph).filter (fun t =>
        t.2.1 == Node.type && t.2.2 == pr .Activity)).length = 8 := by decide +kernel

/-- Section 3.4: reapplying the queries produces additional blank nodes: running the creator
mapping again on its own output plus the input adds a second copy of every blank-node triple
(57 + 48 = 105 triples). -/
theorem reapplying_adds_blank_nodes :
    (runAll [qCreator, qCreator] example1Graph).length = 105 := by decide +kernel

/-! ## Agreement of complex and direct mappings -/

/-- On Example 1, the attributions of the document produced by the Who complex mappings are the
ones the direct mappings infer (Table 4). -/
theorem example1_complex_agrees_with_direct :
    objectsOf (runAll [qCreator, qPublisher] example1Graph) doc (pr .wasAttributedTo) =
      objectsOf (directClosure [] 2 example1Graph) doc (pr .wasAttributedTo) := by decide +kernel

/-- For the When terms they do not agree: the direct mappings give the document two
`prov:generatedAtTime` values, the complex mappings none (they attach the date to a blank
specialization, with the undefined `prov:wasGeneratedAtTime`). -/
theorem example1_dates_disagree :
    objectsOf (runAll [qCreated, qIssued] example1Graph) doc (pr .generatedAtTime) = [] ∧
    (objectsOf (directClosure [] 2 example1Graph) doc (pr .generatedAtTime)).length = 2 := by
  decide +kernel

/-! ## Section 2.2, the two approaches -/

/-- Some entity is both used by and generated by the same activity. -/
def usedAndGeneratedBySame (G : Graph) : Bool :=
  G.any fun t => t.2.1 == pr .used && G.contains (t.2.2, pr .wasGeneratedBy, t.1)

/-- Figure 2 (approach 2): the original resource is both used and generated by the Publish
activity. -/
def figure2 : Graph :=
  [(doc, Node.type, pr .Entity), (.bnode 1 "activity", Node.type, pr .Publish),
   (.bnode 1 "activity", pr .used, doc), (doc, pr .wasGeneratedBy, .bnode 1 "activity"),
   (.bnode 1 "activity", pr .wasAssociatedWith, exn "w3c")]

/-- Section 2.2: approach 2 "implies that ex:prov-dc-20130312 was generated by _:activity and then
used by _:activity afterwards"; approach 1 (the complex mappings) avoids this. -/
theorem approach2_conflates_approach1_not :
    usedAndGeneratedBySame figure2 = true ∧
    usedAndGeneratedBySame (runAll (complexMappings.map (·.2)) example1Graph) = false := by
  decide +kernel

/-! ## Section 3.3.2, the xsd:dateTime condition -/

/-- With the condition as a filter, Example 1's dates (plain literals as printed) give nothing;
an xsd:dateTime literal gives the full template (11 triples). -/
theorem dateTime_condition :
    qCreated.runIf dateTimeOk example1Graph = [] ∧
    (qCreated.run example1Graph).length = 11 ∧
    (qCreated.runIf dateTimeOk
        [(doc, .iri (.dctP .created), .lit "2012-02-28T00:00:00" (some .xsdDateTime))]).length
      = 11 := by decide +kernel

/-! ## Section 3.4, Cleanup -/

def countActivities (c : ProvTerm) (G : Graph) : Nat :=
  (G.filter fun t => t.2.1 == Node.type && t.2.2 == pr c).length

/-- Figure 3 pattern on Example 1: the conflating query makes one Create activity per creator
(four), against five (four from dct:creator, one from dct:created) without it; the four creators
are not merged into one activity (Observation 10). -/
theorem cleanup1_example1 :
    countActivities .Create (qCreatorCreated.run example1Graph) = 4 ∧
    countActivities .Create (runAll [qCreator, qCreated] example1Graph) = 5 := by decide +kernel

/-- The conflating query of Section 3.4 gives the created entity both the agent and the date. -/
theorem cleanup1_single_creator :
    let G : Graph := [(doc, .iri (.dctP .creator), exn "creator"),
                      (doc, .iri (.dctP .created), exn "dateCreation")]
    [(.bnode 1 "activity", pr .wasAssociatedWith, exn "creator"),
     (.bnode 1 "createdEntity", pr .wasGeneratedBy, .bnode 1 "activity"),
     (.bnode 1 "gen", pr .atTime, exn "dateCreation")].all (· ∈ qCreatorCreated.run G) = true ∧
    countActivities .Create (qCreatorCreated.run G) = 1 := by decide +kernel

/-- The pairs Section 3.4 names as referring to the same activity, with the activity classes
their complex mappings use: creator/created and publisher/issued agree, modified/contributor do
not (prov:Modify vs prov:Contribute; Observation 9). -/
theorem same_activity_pairs_classes :
    sameActivityPairs.map (fun (p, q) =>
      ((complexMappings.lookup p).bind activityClass,
       (complexMappings.lookup q).bind activityClass)) =
      [(some .Create, some .Create), (some .Publish, some .Publish),
       (some .Modify, some .Contribute)] := by decide

/-- Figure 4: "Creation precedes publication, so instead of creating different blank nodes for
their respective usage and generation, both activities share the same blank node
(_:createdEntity)." The issue mapping's input is conflated with the creation's output. -/
theorem figure4_ordering :
    let G := runAll [qCreated, qIssued] example1Graph
    let H := conflateInOrder G [(.bnode 1 "createdEntity", .bnode 2 "usedEntity")]
    (.bnode 2 "activity", pr .used, .bnode 1 "createdEntity") ∈ H ∧
    (.bnode 2 "issEntity", pr .wasDerivedFrom, .bnode 1 "createdEntity") ∈ H ∧
    H.all (fun t => t.1 != .bnode 2 "usedEntity" && t.2.2 != .bnode 2 "usedEntity") = true := by
  decide +kernel

/-! ## Section 3.6, the inverse mapping -/

/-- Section 3.6: with the refinements, the inverse of the complex mapping recovers the DC
statements: the inverse dct:creator mapping applied to the output of the dct:creator mapping on
Example 1 gives back exactly the four creator statements. -/
theorem inverse_creator_roundtrip :
    qCreator.inverse.run (qCreator.run example1Graph) =
      [(doc, .iri (.dctP .creator), exn "kai"), (doc, .iri (.dctP .creator), exn "daniel"),
       (doc, .iri (.dctP .creator), exn "simon"), (doc, .iri (.dctP .creator), exn "michael")] := by
  decide +kernel

/-- The same for dct:publisher. -/
theorem inverse_publisher_roundtrip :
    qPublisher.inverse.run (qPublisher.run example1Graph) =
      [(doc, .iri (.dctP .publisher), exn "w3c")] := by decide +kernel

/-! ## Appendix B, changes since the second public working draft -/

/-- Each item of the change list is present in the translation: has_provenance (Table 8),
ProvenanceStatement as a Bundle (Table 5), dct:references as a derivation (Table 4),
RightsAssignment and the rightsHolder mapping (3.2, 3.3.1.4), dct:isVersionOf a superproperty of
prov:wasRevisionOf (Table 6), the dct:date complex mapping (3.3.2.1). -/
theorem appendixB :
    table8.contains ⟨.dctP .provenance, .subPropertyOf, .prov .has_provenance⟩ = true ∧
    table5.contains ⟨.dctC .ProvenanceStatement, .subClassOf, .prov .Bundle⟩ = true ∧
    table4.contains ⟨.dctP .references, .subPropertyOf, .prov .wasDerivedFrom⟩ = true ∧
    refinements.contains ⟨.prov .RightsAssignment, .subClassOf, .prov .Activity⟩ = true ∧
    activityClass qRightsHolder = some .RightsAssignment ∧
    table6.contains ⟨.prov .wasRevisionOf, .subPropertyOf, .dctP .isVersionOf⟩ = true ∧
    (complexMappings.lookup .date).isSome = true := by decide

end Owl2Verify.SemWeb.Full.ProvDc
