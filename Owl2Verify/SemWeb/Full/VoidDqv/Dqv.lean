import Owl2Verify.SemWeb.Full.VoidDqv.DqvData

/-!
  Owl2Verify.SemWeb.Full.VoidDqv.Dqv
  "Data on the Web Best Practices: Data Quality Vocabulary", W3C Working Group Note
  15 December 2016 (https://www.w3.org/TR/vocab-dqv/, saved as src/dqv.html / src/dqv.txt with
  HTML comments removed: several table rows of section 4, e.g. cardinalities, are commented out
  in the HTML and are not part of the rendered document).

  * Section 4 (vocabulary specification) as data (`dqvDoc`), compared with the vocabulary file
    (`dqvFile`, generated in `DqvData`).
  * The prose constraints of sections 4 and E as decidable checks.
  * The examples of sections 5-7 and appendices D, E checked against domains and ranges and
    against the prose constraints; the cross-reference to VoID (6.10) checked against the VoID
    translation.
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv.Dqv

open Owl2Verify.SemWeb.Full.VoidDqv

/-! ## Section 2: namespaces -/

/-- Section 2, the namespace table. -/
def dqvPrefixes : Prefixes :=
  [("daq", "http://purl.org/eis/vocab/daq#"), ("dcat", "http://www.w3.org/ns/dcat#"),
   ("dcterms", "http://purl.org/dc/terms/"), ("dqv", "http://www.w3.org/ns/dqv#"),
   ("duv", "http://www.w3.org/ns/duv#"), ("oa", "http://www.w3.org/ns/oa#"),
   ("prov", "http://www.w3.org/ns/prov#"),
   ("sdmx-attribute", "http://purl.org/linked-data/sdmx/2009/attribute#"),
   ("skos", "http://www.w3.org/2004/02/skos/core#")]

/-- Prefixes used by the examples that the table of section 2 does not declare (the generator
    bound them to their usual namespaces, `iso:` and `ex:` to example namespaces). -/
def undeclaredPrefixesUsed : List String :=
  ["rdf", "rdfs", "owl", "xsd", "qb", "foaf", "odrl", "dc", "void", "ldqd", "iso", "ex"]

theorem undeclared_prefixes_really_undeclared :
    undeclaredPrefixesUsed.all (fun p => (dqvPrefixes.lookup p).isNone) = true := by decide +kernel

/-! ## Section 4: the vocabulary specification, as data -/

/-- Section 4, every table row with formal content, in document order: 4.1 (Quality
    Measurement) to 4.18 (Precision), including the rows on terms of other vocabularies that the
    document copies "to make the document more self-contained" (qb:dataSet, qb:structure,
    odrl:target, oa:hasTarget, oa:hasBody, prov:wasGeneratedBy, prov:wasAttributedTo,
    dcterms:conformsTo, prov:wasDerivedFrom).  "Instance of" rows give typing declarations;
    "Narrower than" is read as `skos:broader` (as in the file); the "Equivalent to" rows of 4.11
    and 4.15, which contain `SubObjectPropertyOf` axioms, are read as those axioms. -/
def dqvDoc : Ontology :=
  [ -- 4.1
   .declClass "dqv:QualityMeasurement",
   .subClassOf "dqv:QualityMeasurement" (.named "qb:Observation"),
   .equivClass "dqv:QualityMeasurement" (.named "daq:Observation"),
   -- 4.1.1
   .declProp "dqv:isMeasurementOf" (.other "qb:DimensionProperty"),
   .domain "dqv:isMeasurementOf" (.named "qb:Observation"),
   .range "dqv:isMeasurementOf" (.named "dqv:Metric"),
   .equivProp "dqv:isMeasurementOf" "daq:metric",
   -- 4.1.2
   .domain "qb:dataSet" (.named "qb:Observation"),
   .range "qb:dataSet" (.named "qb:DataSet"),
   -- 4.1.3
   .declProp "dqv:computedOn" (.other "qb:DimensionProperty"),
   .domain "dqv:computedOn" (.named "dqv:QualityMeasurement"),
   .range "dqv:computedOn" (.named "rdfs:Resource"),
   .equivProp "dqv:computedOn" "daq:computedOn",
   .inverseOf "dqv:computedOn" "dqv:hasQualityMeasurement",
   -- 4.1.4
   .declProp "dqv:value" (.other "qb:MeasureProperty"),
   .declProp "dqv:value" .datatype,
   .domain "dqv:value" (.named "dqv:QualityMeasurement"),
   .equivProp "dqv:value" "daq:value",
   -- 4.2, 4.2.1
   .declClass "dqv:Metric",
   .equivClass "dqv:Metric" (.named "daq:Metric"),
   .domain "dqv:expectedDataType" (.named "dqv:Metric"),
   .range "dqv:expectedDataType" (.dtype "xsd:anySimpleType"),
   .equivProp "dqv:expectedDataType" "daq:expectedDataType",
   -- 4.3, 4.3.1
   .declClass "dqv:Dimension",
   .subClassOf "dqv:Dimension" (.named "skos:Concept"),
   .equivClass "dqv:Dimension" (.named "daq:Dimension"),
   .domain "dqv:inCategory" (.named "dqv:Dimension"),
   .range "dqv:inCategory" (.named "dqv:Category"),
   .inverseOf "dqv:inCategory" "daq:hasDimension",
   -- 4.4
   .declClass "dqv:Category",
   .subClassOf "dqv:Category" (.named "skos:Concept"),
   .equivClass "dqv:Category" (.named "daq:Category"),
   -- 4.5, 4.5.1
   .declClass "dqv:QualityMeasurementDataset",
   .subClassOf "dqv:QualityMeasurementDataset" (.named "qb:DataSet"),
   .equivClass "dqv:QualityMeasurementDataset" (.named "daq:QualityGraph"),
   .domain "qb:structure" (.named "qb:DataSet"),
   .range "qb:structure" (.named "qb:DataStructureDefinition"),
   -- 4.6, 4.6.1
   .declClass "dqv:QualityPolicy",
   .domain "odrl:target" (.named "odrl:Rule"),
   .range "odrl:target" (.named "odrl:Asset"),
   -- 4.7, 4.7.1, 4.7.2
   .declClass "dqv:QualityAnnotation",
   .subClassOf "dqv:QualityAnnotation" (.named "oa:Annotation"),
   .equivClass "dqv:QualityAnnotation" (.hasValue (.named "oa:motivatedBy") (.iri "dqv:qualityAssessment")),
   .domain "oa:hasTarget" (.named "oa:Annotation"),
   .domain "oa:hasBody" (.named "oa:Annotation"),
   -- 4.8, 4.9
   .declClass "dqv:QualityCertificate",
   .subClassOf "dqv:QualityCertificate" (.named "dqv:QualityAnnotation"),
   .declClass "dqv:UserQualityFeedback",
   .subClassOf "dqv:UserQualityFeedback" (.named "dqv:QualityAnnotation"),
   .subClassOf "dqv:UserQualityFeedback" (.named "duv:UserFeedback"),
   -- 4.10, 4.10.1, 4.10.2
   .declClass "dqv:QualityMetadata",
   .subClassOf "dqv:QualityMetadata" (.named "rdfg:Graph"),
   .domain "prov:wasGeneratedBy" (.named "prov:Entity"),
   .range "prov:wasGeneratedBy" (.named "prov:Activity"),
   .domain "prov:wasAttributedTo" (.named "prov:Entity"),
   .range "prov:wasAttributedTo" (.named "prov:Agent"),
   -- 4.11
   .range "dqv:inDimension" (.named "dqv:Dimension"),
   .subPropertyOf (.inv "daq:hasMetric") (.named "dqv:inDimension"),
   -- 4.12
   .range "dcterms:conformsTo" (.named "dcterms:Standard"),
   -- 4.13
   .range "dqv:hasQualityMeasurement" (.named "dqv:QualityMeasurement"),
   .inverseOf "dqv:hasQualityMeasurement" "dqv:computedOn",
   -- 4.14
   .range "dqv:hasQualityMetadata" (.named "dqv:QualityMetadata"),
   -- 4.15
   .range "dqv:hasQualityAnnotation" (.named "dqv:QualityAnnotation"),
   .subPropertyOf (.named "dqv:hasQualityAnnotation") (.inv "oa:hasTarget"),
   -- 4.16
   .domain "prov:wasDerivedFrom" (.named "prov:Entity"),
   .range "prov:wasDerivedFrom" (.named "prov:Entity"),
   -- 4.17, 4.18
   .classAssertion "dqv:qualityAssessment" "oa:Motivation",
   .propAssertion "dqv:qualityAssessment" "skos:broader" (.iri "oa:assessing"),
   .classAssertion "dqv:precision" "dqv:Dimension"]

/-- Axioms proper (no declarations, no `rdfs:Class` typing). -/
def axiomsOnly (o : Ontology) : Ontology := o.filter fun ax => match ax with
  | .declClass _ => false
  | .declProp _ _ => false
  | .classAssertion _ "rdfs:Class" => false
  | _ => true

def docNotInFile : Ontology := (axiomsOnly dqvDoc).filter fun ax => !dqvFile.contains ax
def fileNotInDoc : Ontology := (axiomsOnly dqvFile).filter fun ax => !dqvDoc.contains ax

/-- Document and file compared.  The document states, and the file lacks: the rows on terms of
    other vocabularies (qb, odrl, oa, prov, dcterms), and the definition of
    `dqv:QualityAnnotation` with `oa:motivatedBy`.  The file states instead the restriction on
    `oa:motivation` (a property the Web Annotation vocabulary does not define); everything else
    agrees axiom by axiom. -/
theorem dqv_doc_vs_file :
    docNotInFile =
      [.domain "qb:dataSet" (.named "qb:Observation"),
       .range "qb:dataSet" (.named "qb:DataSet"),
       .domain "qb:structure" (.named "qb:DataSet"),
       .range "qb:structure" (.named "qb:DataStructureDefinition"),
       .domain "odrl:target" (.named "odrl:Rule"),
       .range "odrl:target" (.named "odrl:Asset"),
       .equivClass "dqv:QualityAnnotation" (.hasValue (.named "oa:motivatedBy") (.iri "dqv:qualityAssessment")),
       .domain "oa:hasTarget" (.named "oa:Annotation"),
       .domain "oa:hasBody" (.named "oa:Annotation"),
       .domain "prov:wasGeneratedBy" (.named "prov:Entity"),
       .range "prov:wasGeneratedBy" (.named "prov:Activity"),
       .domain "prov:wasAttributedTo" (.named "prov:Entity"),
       .range "prov:wasAttributedTo" (.named "prov:Agent"),
       .range "dcterms:conformsTo" (.named "dcterms:Standard"),
       .domain "prov:wasDerivedFrom" (.named "prov:Entity"),
       .range "prov:wasDerivedFrom" (.named "prov:Entity")] ∧
    fileNotInDoc =
      [.equivClass "dqv:QualityAnnotation" (.hasValue (.named "oa:motivation") (.iri "dqv:qualityAssessment"))] := by
  decide +kernel

/-- The declarations of the document and the file agree on the classes. -/
theorem dqv_classes :
    dqvFile.classes = ["dqv:QualityMeasurement", "dqv:Metric", "dqv:Dimension", "dqv:Category",
      "dqv:QualityMeasurementDataset", "dqv:QualityPolicy", "dqv:QualityAnnotation",
      "dqv:QualityCertificate", "dqv:UserQualityFeedback", "dqv:QualityMetadata"] ∧
    dqvDoc.classes = dqvFile.classes := by
  decide +kernel

/-- The DQV properties of the file. -/
theorem dqv_props :
    dqvFile.props = ["dqv:isMeasurementOf", "dqv:computedOn", "dqv:value",
      "dqv:expectedDataType", "dqv:inCategory", "dqv:inDimension", "dqv:hasQualityMeasurement",
      "dqv:hasQualityMetadata", "dqv:hasQualityAnnotation"] := by
  decide +kernel

/-- The ontology used for the examples: the file and the axioms of the document that the file
    lacks (so each axiom once; the VoID file is added only for the linkset of 6.10). -/
def dqvAll : Ontology := dqvFile ++ docNotInFile

/-- `dqvAll` has the axioms of file and document (each once). -/
theorem dqvAll_covers : (dqvDoc ++ dqvFile).all dqvAll.contains = true := by decide +kernel

/-! ## 4.7: the definition of quality annotations, document against file -/

/-- An annotation motivated by quality assessment, as in the examples of 6.5-6.8. -/
def annotationGraph : Graph := [⟨.iri ":a", "oa:motivatedBy", .iri "dqv:qualityAssessment"⟩]

/-- With the definition of the document (`ObjectHasValue(oa:motivatedBy
    dqv:qualityAssessment)`), such a resource is entailed to be a `dqv:QualityAnnotation`. -/
theorem doc_classifies_annotation :
    GraphEntails dqvDoc annotationGraph (ty ":a" "dqv:QualityAnnotation") := by
  have h : ty ":a" "dqv:QualityAnnotation" ∈ closure dqvDoc annotationGraph := by decide +kernel
  exact closure_sound _ _ _ h

/-- The rule set applied to the file does not classify it (the file's restriction is on
    `oa:motivation`); it does classify a resource using `oa:motivation`.  (A statement about the
    sound closure, not a proof of non-entailment.) -/
theorem file_closure_annotation :
    (closure dqvFile annotationGraph).contains (ty ":a" "dqv:QualityAnnotation") = false ∧
    (closure dqvFile [⟨.iri ":a", "oa:motivation", .iri "dqv:qualityAssessment"⟩]).contains
      (ty ":a" "dqv:QualityAnnotation") = true := by
  decide +kernel

/-- The other direction of the document's equivalence: a quality certificate is entailed to be
    motivated by quality assessment. -/
theorem doc_certificate_motivated :
    GraphEntails dqvDoc [ty ":c" "dqv:QualityCertificate"]
      ⟨.iri ":c", "oa:motivatedBy", .iri "dqv:qualityAssessment"⟩ := by
  have h : (⟨.iri ":c", "oa:motivatedBy", .iri "dqv:qualityAssessment"⟩ : Triple) ∈
      closure dqvDoc [ty ":c" "dqv:QualityCertificate"] := by decide +kernel
  exact closure_sound _ _ _ h

/-! ## Prose constraints as checks -/

/-- 4.3: "Each quality dimension must have one or more metric to measure it": dimensions (typed
    in the closure `c`) described in the graph `g` that no metric points to with
    `dqv:inDimension`.  (Restricted to dimensions described in `g`: the file's own instance
    `dqv:precision` is in every closure.) -/
def dimensionsWithoutMetric (g c : Graph) : List Term :=
  Graph.dedup ((c.instances "dqv:Dimension").filter fun d =>
    g.any (·.s == d) &&
    !(c.any fun t => t.p == "dqv:inDimension" && t.o == d && c.isA t.s "dqv:Metric"))

/-- 4.7: "Quality annotations must have one oa:motivatedBy statement with an instance of
    oa:Motivation ... We define this instance as dqv:qualityAssessment": quality annotations
    (after closure) without that statement. -/
def annotationsWithoutAssessment (g : Graph) : List Term :=
  Graph.dedup ((g.instances "dqv:QualityAnnotation").filter fun a =>
    !g.has a "oa:motivatedBy" (.iri "dqv:qualityAssessment"))

/-- 4.9: "Besides dqv:qualityAssessment ... one of the predefined instances of oa:Motivation should
    be indicated as motivation to distinguish among the different kinds of feedback". -/
def feedbackWithoutKind (g : Graph) : List Term :=
  Graph.dedup ((g.instances "dqv:UserQualityFeedback").filter fun a =>
    !((g.objs a "oa:motivatedBy").any fun m => m != .iri "dqv:qualityAssessment"))

/-- 4.3.1 / 4.11 usage notes: "those who define new quality metrics should try to ... assign only
    one category to the dimensions" / "only one dimension to the metrics they define". -/
def multiClassified (g : Graph) : List Term :=
  Graph.dedup ((g.filter fun t => t.p == "dqv:inCategory" || (t.p == "dqv:inDimension" && g.isA t.s "dqv:Metric")).filterMap
    fun t => if (Graph.dedup (g.objs t.s t.p)).length > 1 then some t.s else none)

/-- 4.1.3 / 4.13-4.15: "generally expected to be used in statements in which subjects [objects]
    are instances of dcat:Dataset or dcat:Distribution": statements whose resource is typed
    otherwise (untyped resources are not reported, open world). -/
def notDatasetOrDistribution (g : Graph) : List Triple :=
  g.filter fun t =>
    let r := if t.p == "dqv:computedOn" then some t.o
      else if ["dqv:hasQualityMeasurement", "dqv:hasQualityMetadata", "dqv:hasQualityAnnotation"].contains t.p
      then some t.s else none
    match r with
    | some x => (g.any fun u => u.s == x && u.p == rdfType) &&
        !(g.isA x "dcat:Dataset" || g.isA x "dcat:Distribution")
    | none => false

/-- 4.2.1: the expected data type is a datatype "e.g. xsd:boolean, xsd:double": values of
    `dqv:expectedDataType` that are not XML Schema built-in datatypes known to the datatype
    parameter. -/
def unknownExpectedDatatypes (D : Datatypes) (g : Graph) : List Term :=
  (g.filter (·.p == "dqv:expectedDataType")).filterMap fun t => match t.o with
    | .iri d => if D.isDatatype d then none else some t.o
    | _ => some t.o

/-- Number of findings of each prose check on the closure (entailment closure without
    domain/range inference) of a graph under file, document and VoID. -/
def proseChecks (g : Graph) : List Nat :=
  let c := closureNoDR dqvAll g
  [(dimensionsWithoutMetric g c).length, (annotationsWithoutAssessment c).length,
   (feedbackWithoutKind c).length, (multiClassified c).length,
   (notDatasetOrDistribution c).length, (unknownExpectedDatatypes basicDatatypes g).length]

end Owl2Verify.SemWeb.Full.VoidDqv.Dqv
