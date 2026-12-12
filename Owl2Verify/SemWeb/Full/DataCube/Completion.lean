import Owl2Verify.SemWeb.Full.DataCube.ValidationObs

/-!
  Owl2Verify.SemWeb.Full.DataCube.Completion

  Completion pass (December 2026) of the translation of the RDF Data Cube Vocabulary: items of
  the document that were simplified or left out in the first translation, the items found when
  the document was walked again, the full set of RDFS entailment rules that section 10.1 allows
  in place of Phase 1, and checks for the points the second review raised (NDW-17 to NDW-33).

  Every new item has at least one check.  Checks on small graphs are kernel-checked
  (`decide +kernel`); checks that involve the 265 triples of the vocabulary file or the RDFS
  closure of a schema are build-time `#guard` evaluations.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-! ## Section 3: the namespace table -/

/-- Section 3, "The following namespaces are used in this document": prefix and namespace IRI,
in the order of the table (the last three are "Non-normative, used for examples only"). -/
def namespaces : List (String × String) :=
  [("qb", "http://purl.org/linked-data/cube#"),
   ("skos", "http://www.w3.org/2004/02/skos/core#"),
   ("scovo", "http://purl.org/NET/scovo#"),
   ("void", "http://rdfs.org/ns/void#"),
   ("foaf", "http://xmlns.com/foaf/0.1/"),
   ("org", "http://www.w3.org/ns/org#"),
   ("dct", "http://purl.org/dc/terms/"),
   ("owl", "http://www.w3.org/2002/07/owl#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("admingeo", "http://data.ordnancesurvey.co.uk/ontology/admingeo/"),
   ("interval", "http://reference.data.gov.uk/def/intervals/"),
   ("eg", "http://example.org/ns#")]

/-- Section 3: "The namespace identified by the prefix is prepended to the localname to obtain
the full URI." -/
def expandName (pfx localName : String) : Option Term :=
  (namespaces.lookup pfx).map (fun ns => .iri (ns ++ localName))

/-- The `void` namespace (listed in section 3, used nowhere else in the document). -/
def voidNs (l : String) : Term := .iri ("http://rdfs.org/ns/void#" ++ l)

/-- Section 6.2: the namespaces of the SDMX content-oriented guidelines (external resources,
"provided as a convenience and do not form part of the Data Cube specification"). -/
def sdmxNamespaces : List (String × String) :=
  [("sdmx-concept", "http://purl.org/linked-data/sdmx/2009/concept#"),
   ("sdmx-code", "http://purl.org/linked-data/sdmx/2009/code#"),
   ("sdmx-dimension", "http://purl.org/linked-data/sdmx/2009/dimension#"),
   ("sdmx-attribute", "http://purl.org/linked-data/sdmx/2009/attribute#"),
   ("sdmx-measure", "http://purl.org/linked-data/sdmx/2009/measure#")]

/-- The IRI constructors of the module agree with the table of section 3 and with the table of
section 6.2. -/
theorem namespaces_agree :
    expandName "qb" "x" = some (qb "x") ∧ expandName "skos" "x" = some (skos "x") ∧
    expandName "scovo" "x" = some (scovo "x") ∧ expandName "void" "x" = some (voidNs "x") ∧
    expandName "foaf" "x" = some (foaf "x") ∧ expandName "org" "x" = some (orgNs "x") ∧
    expandName "dct" "x" = some (dct "x") ∧ expandName "owl" "x" = some (owl "x") ∧
    expandName "rdf" "x" = some (rdf "x") ∧ expandName "rdfs" "x" = some (rdfs "x") ∧
    expandName "admingeo" "x" = some (admingeo "x") ∧
    expandName "interval" "x" = some (interval "x") ∧ expandName "eg" "x" = some (eg "x") ∧
    namespaces.length = 13 ∧
    sdmxNamespaces.map (fun (_, ns) => Term.iri (ns ++ "x")) =
      [sdmxConcept "x", sdmxCode "x", sdmxDimension "x", sdmxAttribute "x", sdmxMeasure "x"] := by
  decide +kernel

/-! ## Section 4: conformance -/

/-- Section 4: a data interchange is conformant if "the exchanged RDF graphs constitute either
well-formed or well-formed abbreviated Data Cubes" (the other clause, about not using other
vocabularies "instead of ones defined in this vocabulary that could reasonably be used", is a
judgement and is not formalised). -/
def conformantGraph (dm : DatatypeMap) (cfg : Cfg) (g : Graph) : Bool :=
  wellFormed dm cfg g || wellFormedAbbreviated dm cfg g

/-- Section 4: "A conforming data interchange may include terms from other vocabularies": a
`void:` statement on the data set leaves the base cube conformant. -/
theorem foreign_terms_allowed :
    conformantGraph dm {} (baseCube ++ [(dsB, voidNs "sparqlEndpoint", eg "sparql")]) = true ∧
    conformantGraph dm {} tiny = true := by
  decide +kernel

/-! ## Sections 6.4, 10 and 12.7: attachment levels -/

/-- 12.7, `qb:componentAttachment`: "this might be an qb:DataSet, qb:Slice or qb:Observation, or
a qb:MeasureProperty." -/
def attachmentLevels : List Term :=
  [qb "DataSet", qb "Slice", qb "Observation", qb "MeasureProperty"]

/-- 6.4: "The classes which can be used as such attachment levels are all subclasses of
qb:Attachable."  The sub-classes of `qb:Attachable` stated in section 12. -/
def attachableClasses : List String :=
  (docTerms.filter (fun d => d.subClassOf.contains (qb "Attachable"))).map (fun d => d.name)

/-- 6.4 and 12.7 disagree on one class: section 12 makes `qb:DataSet`, `qb:Observation`,
`qb:Slice` sub-classes of `qb:Attachable`, not `qb:MeasureProperty` (Observation 1, NDW-17). -/
def attachable_vs_attachmentLevels : Bool :=
  sameSet attachableClasses ["DataSet", "Observation", "Slice"] &&
  sameSet (attachableClasses.map qb) (attachmentLevels.filter (· != qb "MeasureProperty")) &&
  !(cubeTtl.contains (qb "MeasureProperty", rdfs "subClassOf", qb "Attachable"))

#guard attachable_vs_attachmentLevels

/-- The component specifications whose `qb:componentAttachment` is not one of the four levels
of 12.7 (no integrity constraint checks this). -/
def attachmentIssues (g : Graph) : List Term :=
  (g.filterMap (fun t => if t.2.1 == qb "componentAttachment" && !(attachmentLevels.contains t.2.2)
    then some t.1 else none)).eraseDups

/-- Section 10: "It is also possible to attach attributes to a qb:MeasureProperty in which case
the attribute is intended to apply only to that property and not to the observations in which
that property occurs."  An attribute attached to the measure `eg:m` stays on the measure. -/
def measureAttachment : Graph := tiny ++
  [(eg "dsd", qb "component", bn "c7"), (bn "c7", qb "attribute", eg "unit2"),
   (bn "c7", qb "componentAttachment", qb "MeasureProperty"), (eg "m", eg "unit2", eg "kg")]

theorem measure_attachment_not_pushed_down :
    (normalize measureAttachment).contains (eg "o1", eg "unit2", eg "kg") = false ∧
    (normalize measureAttachment).contains (eg "m", eg "unit2", eg "kg") = true ∧
    attachmentIssues measureAttachment = [] ∧
    attachmentIssues (tiny ++ [(bn "c1", qb "componentAttachment", qb "DataStructureDefinition")])
      = [bn "c1"] := by
  decide +kernel

/-! ## Section 6.4 and 12.7: `qb:componentRequired` and `qb:order` -/

/-- 12.7, `qb:componentRequired`: "Defaults to false (optional)." -/
def specRequired (g : Graph) (spec : Term) : Bool :=
  (objs g spec (qb "componentRequired")).contains trueLit

/-- 6.4: "The qb:componentRequired declaration may only be applied to component specifications
of attributes"; 12.7: "Only applicable to components corresponding to an attribute."  The
specifications that carry `qb:componentRequired` (either value) for a component that is not
typed `qb:AttributeProperty` (on the normalized graph).  IC-6 only checks the value `false`
(Observation 17). -/
def componentRequiredOnNonAttributes (g : Graph) : List Term :=
  (g.filterMap (fun t =>
    if t.2.1 == qb "componentRequired" &&
       (objs g t.1 (qb "componentProperty")).any (fun p => !(g.contains (p, rdfType, qb "AttributeProperty")))
    then some t.1 else none)).eraseDups

/-- `qb:componentRequired true` on the measure of the base cube passes every constraint. -/
def requiredMeasure : Graph := baseCube ++ [(bn "cs2", qb "componentRequired", trueLit)]

theorem required_on_measure :
    violations dm {} requiredMeasure = [] ∧ componentRequiredOnNonAttributes requiredMeasure = [bn "cs2"] ∧
    componentRequiredOnNonAttributes baseCube = [] ∧ specRequired baseCube (bn "cs3") = true ∧
    specRequired baseCube (bn "cs2") = false := by
  decide +kernel

/-- The integer value of `qb:order` on a component specification (range `xsd:int`, 12.7). -/
def orderOf (g : Graph) (spec : Term) : Option Int :=
  match objs g spec (qb "order") with
  | [.lit l _ _] => match parseDecimal l with
    | some (m, 0) => some m
    | _ => none
  | _ => none

/-- Insert into a list sorted by the integer key (stable: equal keys keep their order). -/
def insertByKey (x : Int × Term) : List (Int × Term) → List (Int × Term)
  | [] => [x]
  | y :: ys => if decide (x.1 < y.1) then x :: y :: ys else y :: insertByKey x ys

/-- 12.7, `qb:order`: "Indicates a priority order for the components of sets with this
structure, used to guide presentations - lower order numbers come before higher numbers,
un-numbered components come last."  The component properties of a DSD in that order (on the
normalized graph; un-numbered components in the order of the graph). -/
def componentOrder (g : Graph) (dsd : Term) : List Term :=
  let specs := (objs g dsd (qb "component")).eraseDups
  let numbered := specs.filterMap (fun s => (orderOf g s).map (fun n => (n, s)))
  let sorted := numbered.foldl (fun acc x => insertByKey x acc) []
  let unnumbered := specs.filter (fun s => (orderOf g s).isNone)
  ((sorted.map (·.2)) ++ unnumbered).flatMap (fun s => objs g s (qb "componentProperty"))

/-- Example 4: area (order 1), period (2), sex (3), then the un-numbered measure and attribute. -/
theorem ex4_component_order :
    (componentOrder (normalize ex4) (eg "dsd-le")).take 3 =
      [eg "refArea", eg "refPeriod", sdmxDimension "sex"] ∧
    sameSet ((componentOrder (normalize ex4) (eg "dsd-le")).drop 3)
      [eg "lifeExpectancy", sdmxAttribute "unitMeasure"] = true := by
  decide +kernel

/-- Example 4 with its order numbers reversed in the graph: the order still follows `qb:order`. -/
theorem order_follows_numbers :
    componentOrder [(eg "d", qb "component", bn "x"), (bn "x", qb "componentProperty", eg "b"),
      (bn "x", qb "order", int 2), (eg "d", qb "component", bn "y"),
      (bn "y", qb "componentProperty", eg "c"),
      (eg "d", qb "component", bn "z"), (bn "z", qb "componentProperty", eg "a"),
      (bn "z", qb "order", int 1)] (eg "d") = [eg "a", eg "b", eg "c"] := by
  decide +kernel

/-! ## Section 6.5: the two approaches to multiple measures -/

/-- The observations of a data set. -/
def observationsOf (g : Graph) (ds : Term) : List Term :=
  (g.filterMap (fun t => if t.2.1 == qb "dataSet" && t.2.2 == ds then some t.1 else none)).eraseDups

/-- 6.5: "The Data Cube vocabulary permits either representation approach to be used though they
cannot be mixed within the same data set."  The data sets that mix them: the DSD has the measure
dimension but an observation carries two declared measures (the case of IC-16), or the DSD has
no measure dimension but an observation carries `qb:measureType` (no constraint checks this
case: Observation 17). -/
def mixedMeasureApproaches (g : Graph) : List Term :=
  (instancesOf g (qb "DataSet")).filter (fun ds =>
    (objs g ds (qb "structure")).any (fun dsd =>
      (observationsOf g ds).any (fun o =>
        if usesMeasureDimension g dsd then
          decide (2 ≤ ((measuresOf g dsd).filter (fun m => !(objs g o m).isEmpty)).length)
        else !(objs g o (qb "measureType")).isEmpty)))

/-- 6.5: "In the special case of using qb:measureType as the measure dimension, the set of allowed
measures is assumed to be those measures declared within the DSD" ("an implicit code list").
The observations whose `qb:measureType` is not a measure of the DSD of their data set. -/
def undeclaredMeasureTypes (g : Graph) : List Term :=
  (instancesOf g (qb "Observation")).filter (fun o =>
    (objs g o (qb "dataSet")).any (fun ds => (objs g ds (qb "structure")).any (fun dsd =>
      usesMeasureDimension g dsd &&
      (objs g o (qb "measureType")).any (fun m => !((measuresOf g dsd).contains m)))))

/-- A measure-dimension cube is not mixed; IC-16's graph is; a `qb:measureType` on an
observation of the multi-measure base cube is mixed and passes every constraint. -/
theorem mixed_approaches :
    mixedMeasureApproaches measureDimCube = [] ∧ mixedMeasureApproaches v16 = [ds2] ∧
    mixedMeasureApproaches baseCube = [] ∧
    mixedMeasureApproaches (baseCube ++ [(o1, qb "measureType", mB)]) = [dsB] ∧
    violations dm {} (baseCube ++ [(o1, qb "measureType", mB)]) = [] := by
  decide +kernel

/-- The implicit code list of `qb:measureType`: the observation `eg:e` of `undeclaredMeasure`
(Observation 16) uses the undeclared measure `eg:m3`. -/
theorem implicit_code_list :
    undeclaredMeasureTypes undeclaredMeasure = [eg "e"] ∧ undeclaredMeasureTypes measureDimCube = [] := by
  decide +kernel

/-! ## Section 7.1 and 7.2: Examples 9 to 13 complete -/

/-- Example 11, the slice key, with its label and comment. -/
def ex11Key : Graph :=
  [(eg "sliceByRegion", rdfType, qb "SliceKey"),
   (eg "sliceByRegion", rdfs "label", en "slice by region"),
   (eg "sliceByRegion", rdfs "comment", en "Slice by grouping regions together, fixing sex and time values"),
   (eg "sliceByRegion", qb "componentProperty", eg "refPeriod"),
   (eg "sliceByRegion", qb "componentProperty", sdmxDimension "sex")]

/-- Example 13: the DSD `eg:dsd-le-slice3`, in which the period and sex are attached to the slice,
the data set `eg:dataset-le3`, the slice `eg:slice3` and the three observations that carry only
area and value (the `;` between the blank nodes is read as `,`, Observation 7). -/
def ex13 : Graph := ex1to3 ++ sexDeclaration ++ sexCodeList ++ ex11Key ++
  [(eg "dsd-le-slice3", rdfType, qb "DataStructureDefinition"),
   (eg "dsd-le-slice3", qb "component", bn "e13a"), (bn "e13a", qb "dimension", eg "refArea"),
   (bn "e13a", qb "order", int 1),
   (eg "dsd-le-slice3", qb "component", bn "e13b"), (bn "e13b", qb "dimension", eg "refPeriod"),
   (bn "e13b", qb "order", int 2), (bn "e13b", qb "componentAttachment", qb "Slice"),
   (eg "dsd-le-slice3", qb "component", bn "e13c"), (bn "e13c", qb "dimension", sdmxDimension "sex"),
   (bn "e13c", qb "order", int 3), (bn "e13c", qb "componentAttachment", qb "Slice"),
   (eg "dsd-le-slice3", qb "component", bn "e13d"), (bn "e13d", qb "measure", eg "lifeExpectancy"),
   (eg "dsd-le-slice3", qb "component", bn "e13e"),
   (bn "e13e", qb "attribute", sdmxAttribute "unitMeasure"),
   (bn "e13e", qb "componentAttachment", qb "DataSet"),
   (eg "dsd-le-slice3", qb "sliceKey", eg "sliceByRegion"),
   (eg "dataset-le3", rdfType, qb "DataSet"), (eg "dataset-le3", rdfs "label", en "Life expectancy"),
   (eg "dataset-le3", rdfs "comment",
     en "Life expectancy within Welsh Unitary authorities - extracted from Stats Wales"),
   (eg "dataset-le3", qb "structure", eg "dsd-le-slice3"),
   (eg "dataset-le3", sdmxAttribute "unitMeasure", year), (eg "dataset-le3", qb "slice", eg "slice3"),
   (eg "slice3", rdfType, qb "Slice"), (eg "slice3", qb "sliceStructure", eg "sliceByRegion"),
   (eg "slice3", eg "refPeriod", period "2004"), (eg "slice3", sdmxDimension "sex", sdmxCode "sex-M"),
   (eg "slice3", qb "observation", eg "o1c"), (eg "slice3", qb "observation", eg "o2c"),
   (eg "slice3", qb "observation", eg "o3c")] ++
  [("o1c", "newport_00pr", "76.7"), ("o2c", "cardiff_00pt", "78.7"),
   ("o3c", "monmouthshire_00pp", "76.6")].flatMap (fun (o, a, v) =>
    [(eg o, rdfType, qb "Observation"), (eg o, qb "dataSet", eg "dataset-le3"),
     (eg o, eg "refArea", exGeo a), (eg o, eg "lifeExpectancy", dec v)])

/-- Example 13 normalizes to a well-formed cube in which every observation carries the period,
the sex and the unit; as it stands it is not well-formed (IC-3, IC-8, IC-11). -/
def ex13_ok : Bool :=
  violations dm {} (normalize ex13) == [] &&
  ["o1c", "o2c", "o3c"].all (fun o =>
    (normalize ex13).contains (eg o, eg "refPeriod", period "2004") &&
    (normalize ex13).contains (eg o, sdmxDimension "sex", sdmxCode "sex-M") &&
    (normalize ex13).contains (eg o, sdmxAttribute "unitMeasure", year)) &&
  wellFormedAbbreviated dm {} ex13 && !(wellFormed dm {} ex13)

#guard ex13_ok

/-- Example 13, the dimension order of `eg:dsd-le-slice3`. -/
def ex13_order : Bool :=
  (componentOrder (normalize ex13) (eg "dsd-le-slice3")).take 3 ==
    [eg "refArea", eg "refPeriod", sdmxDimension "sex"]

#guard ex13_order

/-! ## Section 8.2: SKOS hierarchies (recommendation) -/

/-- The properties that count as `skos:narrower`: itself and its sub-properties stated in the
graph (8.2: "skos:narrower relationship, or a sub-property of it"). -/
def narrowerProps (g : Graph) : List Term :=
  skos "narrower" :: reach (fun p => g.filterMap (fun t =>
    if t.2.1 == rdfs "subPropertyOf" && t.2.2 == p then some t.1 else none))
    (2 * g.length + 1) [] [skos "narrower"]

/-- 8.2: "Hierarchical code lists SHOULD be represented using the skos:narrower relationship, or
a sub-property of it, to link from the skos:hasTopConcept codes down through the tree or lattice
of child codes. ... All items are linked to the scheme via skos:inScheme."  The concepts of a
scheme that are not reached from a top concept along `skos:narrower` (or a sub-property). -/
def schemeUnreachable (g : Graph) (scheme : Term) : List Term :=
  let tops := objs g scheme (skos "hasTopConcept")
  let step := fun c => (narrowerProps g).flatMap (fun p => objs g c p)
  let reached := tops ++ reach step (2 * g.length + 1) [] tops
  (g.filterMap (fun t => if t.2.1 == skos "inScheme" && t.2.2 == scheme then some t.1 else none)).eraseDups
    |>.filter (fun c => !(reached.contains c))

/-- A small hierarchical scheme: top `eg:A`, `eg:A skos:narrower eg:B`; `eg:C` in the scheme. -/
def skosHier : Graph :=
  [(eg "S", rdfType, skos "ConceptScheme"), (eg "S", skos "hasTopConcept", eg "A"),
   (eg "A", skos "inScheme", eg "S"), (eg "B", skos "inScheme", eg "S"), (eg "C", skos "inScheme", eg "S"),
   (eg "A", skos "narrower", eg "B")]

theorem skos_hierarchy_checks :
    schemeUnreachable sexCodeList (sdmxCode "sex") = [] ∧ schemeUnreachable skosHier (eg "S") = [eg "C"] ∧
    schemeUnreachable (skosHier ++ [(eg "narrowerGeo", rdfs "subPropertyOf", skos "narrower"),
      (eg "B", eg "narrowerGeo", eg "C")]) (eg "S") = [] := by
  decide +kernel

/-! ## Section 12.10: several hierarchies over the same concepts -/

/-- 12.10, `qb:HierarchicalCodeList`: "The same concepts may be members of multiple hierarchies
provided that different qb:parentChildProperty values are used for each hierarchy."  The ordered
pairs of distinct hierarchies that share a concept and an IRI parent-child property. -/
def hierarchiesSharingProperty (g : Graph) : List (Term × Term) :=
  let hs := instancesOf g (qb "HierarchicalCodeList")
  hs.flatMap (fun h1 => hs.filterMap (fun h2 =>
    if h1 != h2 && (objs g h1 (qb "parentChildProperty")).any (fun p => p.isIri &&
        (objs g h2 (qb "parentChildProperty")).contains p &&
        (hierarchyNodes g h1 p).any (fun c => (hierarchyNodes g h2 p).contains c))
    then some (h1, h2) else none))

/-- The two hierarchies of `twoHierCube` (Observation 12) use different properties, as 12.10
asks; a second hierarchy with the same property over `eg:v2` does not. -/
theorem hierarchies_sharing :
    hierarchiesSharingProperty twoHierCube = [] ∧
    hierarchiesSharingProperty (hierCube ++ [(eg "h2", rdfType, qb "HierarchicalCodeList"),
      (eg "h2", qb "hierarchyRoot", eg "v2"), (eg "h2", qb "parentChildProperty", pB)]) =
      [(hB, eg "h2"), (eg "h2", hB)] := by
  decide +kernel

/-! ## Section 9: metadata, Examples 18 and 19 -/

def sdmxSubjectTerm (l : String) : Term := sdmxSubject l

/-- Example 18 (the part before "..."). -/
def ex18 : Graph :=
  [(eg "dataset1", rdfType, qb "DataSet"), (eg "dataset1", rdfs "label", en "Life expectancy"),
   (eg "dataset1", dct "title", en "Life expectancy"),
   (eg "dataset1", rdfs "comment", en "Life expectancy within Welsh Unitary authorities - extracted from Stats Wales"),
   (eg "dataset1", dct "description", en "Life expectancy within Welsh Unitary authorities - extracted from Stats Wales"),
   (eg "dataset1", dct "issued", typed "2010-08-11" "date"),
   (eg "dataset1", dct "subject", sdmxSubjectTerm "3.2"), (eg "dataset1", dct "subject", sdmxSubjectTerm "1.4"),
   (eg "dataset1", dct "subject", eg "Wales")]

def exampleOrg : Term := .iri "http://example.com/meta#organization"

/-- Example 19. -/
def ex19 : Graph :=
  [(eg "dataset1", rdfType, qb "DataSet"), (eg "dataset1", dct "publisher", exampleOrg),
   (exampleOrg, rdfType, orgNs "Organization"), (exampleOrg, rdfType, foaf "Agent"),
   (exampleOrg, rdfs "label", .lit "Example org" (nsXsd ++ "string") "")]

/-- 9.1: "We encourage use of dct:subject to record such a classification of a whole data set."
The data sets without `dct:subject`. -/
def unclassifiedDataSets (g : Graph) : List Term :=
  (instancesOf g (qb "DataSet")).filter (fun ds => (objs g ds (dct "subject")).isEmpty)

/-- 9.2: "The organization should be represented as an instance of foaf:Agent, or some more
specific subclass such as org:Organization."  The publishers of a data set that are not typed
`foaf:Agent` or a class that the graph makes a (transitive) sub-class of `foaf:Agent`.  Whether
`org:Organization` is such a sub-class is stated by the ORG vocabulary, not by this document: it
must be in the graph. -/
def publishersNotAgents (g : Graph) (ds : Term) : List Term :=
  let agentClasses := foaf "Agent" :: reach (fun c => g.filterMap (fun t =>
    if t.2.1 == rdfs "subClassOf" && t.2.2 == c then some t.1 else none)) (2 * g.length + 1) [] [foaf "Agent"]
  (objs g ds (dct "publisher")).filter (fun p =>
    !((objs g p rdfType).any (fun c => agentClasses.contains c)))

theorem metadata_examples :
    missingMetadata ex18 (eg "dataset1") = [dct "modified", dct "publisher", dct "license"] ∧
    unclassifiedDataSets ex18 = [] ∧ unclassifiedDataSets ex19 = [eg "dataset1"] ∧
    publishersNotAgents ex19 (eg "dataset1") = [] ∧
    publishersNotAgents (ex19.filter (· != (exampleOrg, rdfType, foaf "Agent"))) (eg "dataset1") = [exampleOrg] ∧
    publishersNotAgents ((ex19.filter (· != (exampleOrg, rdfType, foaf "Agent"))) ++
      [(orgNs "Organization", rdfs "subClassOf", foaf "Agent")]) (eg "dataset1") = [] := by
  decide +kernel

/-! ## IC-19 and SKOS S36: ordered collections -/

/-- The base cube with the dimension coded by an ordered collection given only by
`skos:memberList ( eg:v1 eg:v2 )`, typed both `skos:Collection` and `skos:OrderedCollection`. -/
def orderedCube (items : List Term) (asCollection : Bool) : Graph :=
  (baseCube.filter (fun t => !(t.1 == o1 && t.2.1 == dimB) && !(t.1 == o2 && t.2.1 == dimB))) ++
  [(o1, dimB, eg "v1"), (o2, dimB, eg "v2"),
   (dimB, qb "codeList", eg "coll"), (eg "coll", rdfType, skos "OrderedCollection"),
   (eg "v1", rdfType, skos "Concept"), (eg "v2", rdfType, skos "Concept")] ++
  (if asCollection then [(eg "coll", rdfType, skos "Collection")] else []) ++
  (match items with
   | [a, b] => [(eg "coll", skos "memberList", bn "l1"), (bn "l1", rdf "first", a),
       (bn "l1", rdf "rest", bn "l2"), (bn "l2", rdf "first", b), (bn "l2", rdf "rest", rdf "nil")]
   | [a] => [(eg "coll", skos "memberList", bn "l1"), (bn "l1", rdf "first", a),
       (bn "l1", rdf "rest", rdf "nil")]
   | _ => [(eg "coll", skos "memberList", rdf "nil")])

/-- With S36 materialized (as IC-19 requires) the ordered collection passes; the raw query on
the unmaterialized graph would report a violation; a value missing from the list is reported. -/
theorem ic19_memberList :
    violations dm {} (orderedCube [eg "v1", eg "v2"] true) = [] ∧
    ask (orderedCube [eg "v1", eg "v2"] true) ic19b = true ∧
    violations dm {} (orderedCube [eg "v1"] true) = [19] := by
  decide +kernel

/-- SKOS S29 ("skos:OrderedCollection is a sub-class of skos:Collection") is not among the
entailments IC-19 asks to materialize: a collection typed only `skos:OrderedCollection` (as in
Example 41 of the SKOS Reference) is not matched by `?list a skos:Collection`, and a value
missing from its list is not reported (Observation 19). -/
theorem ic19_orderedCollection_only :
    violations dm {} (orderedCube [eg "v1"] false) = [] := by
  decide +kernel

/-! ## IC-12: unknown datatypes and `MIN` (Observation 5, NDW-21) -/

/-- The base cube with a second dimension `eg:dimC` whose values have the datatype `eg:code`
(not in the datatype map). -/
def codeCube (o3code : String) : Graph := baseCube ++
  [(dsdB, qb "component", bn "cs4"), (bn "cs4", qb "componentProperty", eg "dimC"),
   (eg "dimC", rdfType, qb "DimensionProperty"), (eg "dimC", rdfs "range", eg "Code"),
   (o1, eg "dimC", .lit "A" (nsEg ++ "code") ""), (o2, eg "dimC", .lit "A" (nsEg ++ "code") ""),
   (o3, rdfType, qb "Observation"), (o3, qb "dataSet", dsB), (o3, dimB, int 1),
   (o3, eg "dimC", .lit o3code (nsEg ++ "code") ""), (o3, mB, int 12), (o3, aB, typed "x" "string")]

/-- `eg:o1` and `eg:o3` agree on `eg:dim` and have the codes `"A"` and `"B"` of an unknown
datatype: `=` is a type error (SPARQL 1.1 section 17.4.1.7), `MIN` over the group is an error,
and IC-12 reports nothing (as Jena and Oxigraph do; RDF4J and rdflib report a duplicate).  With
the same code the two observations are duplicates. -/
theorem ic12_unknown_datatype :
    violations dm {} (codeCube "B") = [] ∧ violations dm {} (codeCube "A") = [12] := by
  decide +kernel

/-! ## IC-17 under SPARQL 1.1 (Observation 11, NDW-27) -/

/-- Under SPARQL 1.1 as written, the cube that lacks the observation for one measure at a point
is well-formed: IC-17 can never fire. -/
theorem missing_measure_wellFormed_strict : wellFormed dm {} v17 = true := by decide +kernel

/-- Under the lenient reading of `HAVING` it is not. -/
theorem missing_measure_not_wellFormed_lenient : wellFormed dm lenientCfg v17 = false := by
  decide +kernel

/-! ## Section 10.1: full RDFS closure in place of Phase 1

RDF Semantics (W3C Recommendation 10 February 2004, the [RDF-MT] reference of the document),
section 7: the RDF and RDFS entailment rules and the axiomatic triples.  Rule lg ("literal
generalization") allocates a blank node to each literal; here the literal itself stands for
that node (generalized RDF: a literal may be a subject), which is the same graph up to the
renaming of those blank nodes, so rule gl is not needed.  Rule rdf2 (well-typed XML literals) is
omitted: no XML literal occurs in the document, and it needs an XML parser.  The infinitely many
axiomatic triples for `rdf:_1`, `rdf:_2`, ... are generated for the `rdf:_n` that occur in the
graph. -/

/-- The RDF axiomatic triples (RDF-MT 3.1) and the RDFS axiomatic triples (RDF-MT 4.1), without
the `rdf:_n` family. -/
def rdfsAxioms : Graph :=
  [(rdfType, rdfType, rdf "Property"), (rdf "subject", rdfType, rdf "Property"),
   (rdf "predicate", rdfType, rdf "Property"), (rdf "object", rdfType, rdf "Property"),
   (rdf "first", rdfType, rdf "Property"), (rdf "rest", rdfType, rdf "Property"),
   (rdf "value", rdfType, rdf "Property"), (rdf "nil", rdfType, rdf "List"),
   (rdfType, rdfs "domain", rdfs "Resource"), (rdfs "domain", rdfs "domain", rdf "Property"),
   (rdfs "range", rdfs "domain", rdf "Property"), (rdfs "subPropertyOf", rdfs "domain", rdf "Property"),
   (rdfs "subClassOf", rdfs "domain", rdfs "Class"), (rdf "subject", rdfs "domain", rdf "Statement"),
   (rdf "predicate", rdfs "domain", rdf "Statement"), (rdf "object", rdfs "domain", rdf "Statement"),
   (rdfs "member", rdfs "domain", rdfs "Resource"), (rdf "first", rdfs "domain", rdf "List"),
   (rdf "rest", rdfs "domain", rdf "List"), (rdfs "seeAlso", rdfs "domain", rdfs "Resource"),
   (rdfs "isDefinedBy", rdfs "domain", rdfs "Resource"), (rdfs "comment", rdfs "domain", rdfs "Resource"),
   (rdfs "label", rdfs "domain", rdfs "Resource"), (rdf "value", rdfs "domain", rdfs "Resource"),
   (rdfType, rdfs "range", rdfs "Class"), (rdfs "domain", rdfs "range", rdfs "Class"),
   (rdfs "range", rdfs "range", rdfs "Class"), (rdfs "subPropertyOf", rdfs "range", rdf "Property"),
   (rdfs "subClassOf", rdfs "range", rdfs "Class"), (rdf "subject", rdfs "range", rdfs "Resource"),
   (rdf "predicate", rdfs "range", rdfs "Resource"), (rdf "object", rdfs "range", rdfs "Resource"),
   (rdfs "member", rdfs "range", rdfs "Resource"), (rdf "first", rdfs "range", rdfs "Resource"),
   (rdf "rest", rdfs "range", rdf "List"), (rdfs "seeAlso", rdfs "range", rdfs "Resource"),
   (rdfs "isDefinedBy", rdfs "range", rdfs "Resource"), (rdfs "comment", rdfs "range", rdfs "Literal"),
   (rdfs "label", rdfs "range", rdfs "Literal"), (rdf "value", rdfs "range", rdfs "Resource"),
   (rdf "Alt", rdfs "subClassOf", rdfs "Container"), (rdf "Bag", rdfs "subClassOf", rdfs "Container"),
   (rdf "Seq", rdfs "subClassOf", rdfs "Container"),
   (rdfs "ContainerMembershipProperty", rdfs "subClassOf", rdf "Property"),
   (rdfs "isDefinedBy", rdfs "subPropertyOf", rdfs "seeAlso"),
   (rdf "XMLLiteral", rdfType, rdfs "Datatype"), (rdf "XMLLiteral", rdfs "subClassOf", rdfs "Literal"),
   (rdfs "Datatype", rdfs "subClassOf", rdfs "Class")]

/-- `rdf:_n` for some `n ≥ 1`. -/
def isContainerMembership : Term → Bool
  | .iri s =>
    let pre := (nsRdf ++ "_").toList
    let cs := s.toList
    let d : List Char := cs.drop pre.length
    cs.take pre.length == pre && !d.isEmpty && d.all Char.isDigit && d.head? != some '0'
  | _ => false

/-- The axiomatic triples of the `rdf:_n` that occur in the graph. -/
def containerMembershipAxioms (g : Graph) : Graph :=
  ((g.flatMap (fun t => [t.1, t.2.1, t.2.2])).filter isContainerMembership).eraseDups.flatMap (fun x =>
    [(x, rdfType, rdf "Property"), (x, rdfType, rdfs "ContainerMembershipProperty"),
     (x, rdfs "domain", rdfs "Resource"), (x, rdfs "range", rdfs "Resource")])

/-- A plain literal (RDF 2004: without datatype; in this module `rdf:langString` or no datatype). -/
def isPlainLiteral : Term → Bool
  | .lit _ d _ => d == "" || d == nsRdf ++ "langString"
  | _ => false

/-- One round of all RDF and RDFS entailment rules of RDF-MT 7.1 and 7.3 (rdf1, rdfs1 to
rdfs13; rdf2 omitted): the six rules of `rdfsStep` and rdf1, rdfs1, rdfs4a, rdfs4b, rdfs6,
rdfs8, rdfs10, rdfs12, rdfs13. -/
def rdfsFullStep (g : Graph) : Graph :=
  let tyObj (c : Term) := g.filterMap (fun t => if t.2.1 == rdfType && t.2.2 == c then some t.1 else none)
  let rdf1 := g.map (fun t => (t.2.1, rdfType, rdf "Property"))
  let r1 := g.filterMap (fun t => if isPlainLiteral t.2.2 then some (t.2.2, rdfType, rdfs "Literal") else none)
  let r4a := g.map (fun t => (t.1, rdfType, rdfs "Resource"))
  let r4b := g.map (fun t => (t.2.2, rdfType, rdfs "Resource"))
  let r6 := (tyObj (rdf "Property")).map (fun u => (u, rdfs "subPropertyOf", u))
  let r8 := (tyObj (rdfs "Class")).map (fun u => (u, rdfs "subClassOf", rdfs "Resource"))
  let r10 := (tyObj (rdfs "Class")).map (fun u => (u, rdfs "subClassOf", u))
  let r12 := (tyObj (rdfs "ContainerMembershipProperty")).map (fun u => (u, rdfs "subPropertyOf", rdfs "member"))
  let r13 := (tyObj (rdfs "Datatype")).map (fun u => (u, rdfs "subClassOf", rdfs "Literal"))
  (rdfsStep g).addAll (rdf1 ++ r1 ++ r4a ++ r4b ++ r6 ++ r8 ++ r10 ++ r12 ++ r13)

/-- The RDFS closure: the graph with the axiomatic triples, closed under `rdfsFullStep`, with
`fuel` rounds (the result is checked to be a fixpoint where it is used). -/
def rdfsFullClosure (fuel : Nat) (g : Graph) : Graph :=
  let rec go : Nat → Graph → Graph
    | 0, g => g
    | n + 1, g =>
      let g' := rdfsFullStep g
      if g'.length == g.length then g else go n g'
  go fuel (g.addAll (rdfsAxioms ++ containerMembershipAxioms g))

/-- `g` is closed under all the rules. -/
def rdfsFullClosed (g : Graph) : Bool := (rdfsFullStep g).length == g.length

/-- Normalization with the RDFS closure of the data and the vocabulary schema in place of
Phase 1 (10.1: "Data Cube processors MAY apply full RDFS closure in place of the update
operation defined here"). -/
def normalizeRdfs (g : Graph) : Graph :=
  normalizeWith (rdfsFullClosure 10) (g ++ vocabSchema)

/-- A typed data set whose DSD is untyped and has no measure (the input of NDW-18). -/
def untypedDsd : Graph := [(eg "ds", rdfType, qb "DataSet"), (eg "ds", qb "structure", eg "dsd")]

/-- NDW-18 (Observation 2): the two permitted normalizations give different verdicts.  Kernel
version, with the one schema triple of the file that matters (`qb:structure rdfs:range
qb:DataStructureDefinition`) and the six-rule closure. -/
theorem rdfs_changes_ic3 :
    violations dm {} (normalize untypedDsd) = [] ∧
    violations dm {} (normalizeWith (rdfsClosure 3)
      (untypedDsd ++ [(qb "structure", rdfs "range", qb "DataStructureDefinition")])) = [3] := by
  decide +kernel

/-- (`#guard`.) The same with the full RDFS closure and every schema triple of the published
vocabulary file; the closure is a fixpoint; the schema triple used above is in the file. -/
def rdfs_changes_ic3_full : Bool :=
  cubeTtl.contains (qb "structure", rdfs "range", qb "DataStructureDefinition") &&
  violations dm {} (normalizeRdfs untypedDsd) == [3] &&
  rdfsFullClosed (rdfsFullClosure 10 (untypedDsd ++ vocabSchema))

#guard rdfs_changes_ic3_full

/-- (`#guard`.) 10.1: "These closure operations are implied by the RDFS semantics of the Data
Cube vocabulary": every triple Phase 1 adds to `tiny` is in the full RDFS closure. -/
def phase1_implied_by_full_rdfs : Bool :=
  let c := rdfsFullClosure 10 (tiny ++ vocabSchema)
  (applyUpdates phase1 tiny).all (fun t => c.contains t) && rdfsFullClosed c

#guard phase1_implied_by_full_rdfs

/-- (`#guard`.) Small checks of the extra rules: rdf1, rdfs1, rdfs4a, rdfs8, rdfs12 (with rdfs7)
and the `rdf:_n` axioms; `rdf:_02` is not a container membership property. -/
def rdfs_full_rules : Bool :=
  let c := rdfsFullClosure 10 [(eg "a", rdf "_2", eg "b"), (eg "a", rdfs "label", en "x")]
  c.contains (rdf "_2", rdfType, rdf "Property") &&
  c.contains (eg "a", rdfType, rdfs "Resource") &&
  c.contains (rdf "_2", rdfs "subPropertyOf", rdfs "member") &&
  c.contains (eg "a", rdfs "member", eg "b") &&
  c.contains (en "x", rdfType, rdfs "Literal") &&
  c.contains (rdfs "Class", rdfs "subClassOf", rdfs "Resource") &&
  rdfsFullClosed c && !(isContainerMembership (rdf "_02"))

#guard rdfs_full_rules

/-! ## Phase 1 does not expand `qb:measureDimension` (Observation 18) -/

/-- The measure-dimension cube with its measure dimension declared by `qb:measureDimension`
(12.7: "An alternative to qb:componentProperty which makes explicit that the component is a
measure dimension") instead of `qb:componentProperty`. -/
def measureDimensionCube : Graph :=
  measureDimCube.map (fun t => if t == (bn "ms2", qb "componentProperty", qb "measureType")
    then (bn "ms2", qb "measureDimension", qb "measureType") else t)

/-- Phase 1 expands `qb:dimension`, `qb:measure` and `qb:attribute` but not the fourth
sub-property `qb:measureDimension`, so the normalized cube looks like a multi-measure cube with
the dimension `eg:time` only: IC-12 (the two observations agree on the time) and IC-14 (each
lacks one measure) fire.  With the RDFS closure (here rdfs7 with the file's
`qb:measureDimension rdfs:subPropertyOf qb:componentProperty`) the cube is well-formed. -/
theorem measureDimension_not_expanded :
    violations dm {} (normalize measureDimensionCube) = [12, 14] ∧
    violations dm {} (normalizeWith (rdfsClosure 3) (measureDimensionCube ++
      [(qb "measureDimension", rdfs "subPropertyOf", qb "componentProperty")])) = [] := by
  decide +kernel

/-- (`#guard`.) The file has that statement, and full RDFS normalization agrees. -/
def measureDimension_full : Bool :=
  cubeTtl.contains (qb "measureDimension", rdfs "subPropertyOf", qb "componentProperty") &&
  violations dm {} (normalizeRdfs measureDimensionCube) == []

#guard measureDimension_full

end Owl2Verify.SemWeb.Full.DataCube
