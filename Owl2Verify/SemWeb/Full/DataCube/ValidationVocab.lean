import Owl2Verify.SemWeb.Full.DataCube.DocExamples

/-!
  Owl2Verify.SemWeb.Full.DataCube.ValidationVocab

  Checks on the vocabulary (sections 1.1 and 12 against the published Turtle file) and on the
  normalization algorithm (section 10.1).
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-! ## Section 1.1 and section 12 against the file -/

/-- The vocabulary index of 1.1 lists the 15 classes of section 12. -/
theorem index_classes : sameSet indexClasses (docNames .cls) = true := by decide +kernel

/-- The vocabulary index of 1.1 lists the 21 properties of section 12. -/
theorem index_properties : sameSet indexProperties (docNames .prop) = true := by decide +kernel

theorem counts : indexClasses.length = 15 ∧ indexProperties.length = 21 ∧ docTerms.length = 36 := by
  decide +kernel

/-- (Build-time check with `#guard`; the kernel runs out of memory on the 265 triples.) Every class and property of section 12 has the same super-classes, super-properties,
equivalences, domains and ranges in the published file, except that the file states
`owl:equivalentProperty scovo:dataset` for `qb:dataSet`, which section 12 omits. -/
def doc_vs_file_structure : Bool := structuralDiffs == [("dataSet", "equivalent")]

#guard doc_vs_file_structure

/-- (`#guard`.) The structural statements that only the file makes: the equivalence above, four
`owl:disjointWith` statements between the classes of dimensions, attributes and measures, and the
blank-node range of `qb:codeList` (the `owl:unionOf` of section 12). -/
def file_only_statements : Bool :=
    fileOnly == [(qb "dataSet", owl "equivalentProperty", scovo "dataset"),
      (qb "DimensionProperty", owl "disjointWith", qb "MeasureProperty"),
      (qb "AttributeProperty", owl "disjointWith", qb "MeasureProperty"),
      (qb "MeasureProperty", owl "disjointWith", qb "AttributeProperty"),
      (qb "MeasureProperty", owl "disjointWith", qb "DimensionProperty"),
      (qb "codeList", rdfs "range", .bnode "b6")]

#guard file_only_statements

/-- (`#guard`.) Every structural statement of section 12 (apart from the union range) is in the file. -/
def doc_statements_in_file : Bool := docOnly == []

#guard doc_statements_in_file

-- (`#guard`.) All 36 terms are typed `rdfs:Class` or `rdf:Property` in the file.
#guard typedInFile

/-- (Build-time check with `#guard`, not a kernel proof: long strings.) The comment of 31 of the 36 terms differs textually between section 12 and the file (case,
final full stop, wording); 10 differ in more than letter case, spacing and punctuation. -/
def comment_differences : Bool := commentDiffs.length == 31 &&
    commentDiffsNormalized == ["ComponentProperty", "DimensionProperty", "AttributeProperty",
      "MeasureProperty", "measureType", "componentRequired", "componentAttachment",
      "sliceStructure", "HierarchicalCodeList", "parentChildProperty"]

#guard comment_differences

/-! ## RDFS meaning of the vocabulary and Phase 1 -/

/-- A small abbreviated graph for checks of the normalization algorithm: a data set with
one slice and two observations, an attribute attached to the data set, a dimension attached to
the slice, a slice key. -/
def tiny : Graph :=
  [(eg "ds", rdfType, qb "DataSet"), (eg "ds", qb "structure", eg "dsd"),
   (eg "ds", eg "unit", eg "Year"), (eg "ds", qb "slice", eg "s1"),
   (eg "dsd", rdfType, qb "DataStructureDefinition"),
   (eg "dsd", qb "component", bn "c1"), (bn "c1", qb "dimension", eg "dim"),
   (bn "c1", qb "componentAttachment", qb "Slice"),
   (eg "dsd", qb "component", bn "c2"), (bn "c2", qb "measure", eg "m"),
   (eg "dsd", qb "component", bn "c3"), (bn "c3", qb "attribute", eg "unit"),
   (bn "c3", qb "componentRequired", trueLit), (bn "c3", qb "componentAttachment", qb "DataSet"),
   (eg "dsd", qb "component", bn "c4"), (bn "c4", qb "dimension", eg "area"),
   (eg "dsd", qb "sliceKey", eg "sk"), (eg "sk", rdfType, qb "SliceKey"),
   (eg "sk", qb "componentProperty", eg "dim"),
   (eg "dim", rdfs "range", xsd "integer"), (eg "area", rdfs "range", xsd "integer"),
   (eg "s1", rdfType, qb "Slice"), (eg "s1", qb "sliceStructure", eg "sk"),
   (eg "s1", eg "dim", int 5), (eg "s1", qb "observation", eg "o1"),
   (eg "s1", qb "observation", eg "o2"),
   (eg "o1", qb "dataSet", eg "ds"), (eg "o1", eg "area", int 1), (eg "o1", eg "m", int 10),
   (eg "o2", qb "dataSet", eg "ds"), (eg "o2", eg "area", int 2), (eg "o2", eg "m", int 11)]

/-- The schema triples of the vocabulary file (domains, ranges, sub-classes, sub-properties). -/
def vocabSchema : Graph :=
  cubeTtl.filter (fun t => [rdfs "domain", rdfs "range", rdfs "subClassOf",
    rdfs "subPropertyOf"].contains t.2.1)

/-- The codeList entry of the file, read from the graph: domain, and the `owl:unionOf` range of
section 12 (kernel-checked). -/
theorem codeList_entry :
    docTerms.head?.map (fun d => d.name) = some "DataSet" ∧
    objs cubeTtl (qb "codeList") (rdfs "domain") = [qb "CodedProperty"] ∧
    graphRange cubeTtl (qb "codeList") =
      .unionOf [skos "ConceptScheme", skos "Collection", qb "HierarchicalCodeList"] := by
  decide +kernel

/-- (Build-time check with `#guard`.) Phase 1 only adds what the RDFS closure of the data and the vocabulary also contains
(the document: "These closure operations are implied by the RDFS semantics of the Data Cube
vocabulary"), checked on the abbreviated graph `tiny`. -/
def phase1_implied_by_rdfs : Bool :=
  (applyUpdates phase1 tiny).all (fun t => (rdfsClosure 4 (tiny ++ vocabSchema)).contains t)

#guard phase1_implied_by_rdfs

end Owl2Verify.SemWeb.Full.DataCube
