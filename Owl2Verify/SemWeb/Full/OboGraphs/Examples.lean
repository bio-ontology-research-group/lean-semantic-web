import Owl2Verify.SemWeb.Full.OboGraphs.Proofs
/-!
  Owl2Verify.SemWeb.Full.OboGraphs.Examples

  Checks against the documents' own examples and the repository's example files (commit
  4cbeffa235f850a1f6df3bbe5c37ee631dea93b4).  Expected values are copied from the README, the
  mapping document and the files under `examples/`; where those files use full IRIs with a
  long common prefix, the ontologies below use the compact form stated in each comment.
-/

namespace Owl2Verify.SemWeb.Full.OboGraphs.Examples

open Owl2Verify.SemWeb.Full.OboGraphs

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 200000

/-- Subject, predicate and object of the edges of a graph. -/
def triples (es : List Edge) : List (Option String × Option String × Option String) :=
  es.map (fun e => (e.sub, e.pred, e.obj))

/-- JSON of a node with id and label. -/
def nodeJ (id lbl : String) : Json := .obj [("id", .str id), ("lbl", .str lbl)]

/-- JSON of an edge, with the subject member named `k`. -/
def edgeJ (k s p o : String) : Json := .obj [(k, .str s), ("pred", .str p), ("obj", .str o)]

/-! ## README: the core example and the Uberon subgraph -/

/-- README, first example ("forelimb SubClassOf limb"), placed in a graph document, with the
subject member written `subj` as in the README. -/
def readmeCore : Json :=
  .obj [("graphs", .arr [.obj [
    ("nodes", .arr [nodeJ "UBERON:0002102" "forelimb", nodeJ "UBERON:0002101" "limb"]),
    ("edges", .arr [edgeJ "subj" "UBERON:0002102" "is_a" "UBERON:0002101"])]])]

/-- The README example is schema-valid (unknown members are allowed) ... -/
theorem readmeCore_valid : validDocument readmeCore = true := by decide +kernel

/-- ... but under the schema's member names its edge has no subject (Observation 1). -/
theorem readmeCore_subj_lost :
    ((decodeDocument readmeCore).map (fun d => d.graphs.map (fun g => triples g.edges))) =
      some [[(none, some "is_a", some "UBERON:0002101")]] := by decide +kernel

/-- README, "Basic OBO Graphs": the Uberon subgraph (four nodes, two part-of and two is_a
edges), with the subject member written `sub` as in the schema. -/
def readmeUberon (k : String) : Json :=
  .obj [("graphs", .arr [.obj [
    ("nodes", .arr [nodeJ "UBERON:0002470" "autopod region", nodeJ "UBERON:0002102" "forelimb",
                    nodeJ "UBERON:0002101" "limb", nodeJ "UBERON:0002398" "manus"]),
    ("edges", .arr [edgeJ k "UBERON:0002102" "is_a" "UBERON:0002101",
                    edgeJ k "UBERON:0002398" "part_of" "UBERON:0002102",
                    edgeJ k "UBERON:0002398" "is_a" "UBERON:0002470",
                    edgeJ k "UBERON:0002470" "part_of" "UBERON:0002101"])]])]

/-- The four edges of the README example, as printed there. -/
def uberonTriples : List (Option String × Option String × Option String) :=
  [(some "UBERON:0002102", some "is_a", some "UBERON:0002101"),
   (some "UBERON:0002398", some "part_of", some "UBERON:0002102"),
   (some "UBERON:0002398", some "is_a", some "UBERON:0002470"),
   (some "UBERON:0002470", some "part_of", some "UBERON:0002101")]

theorem readmeUberon_decodes :
    ((decodeDocument (readmeUberon "sub")).map (fun d => d.graphs.map (fun g =>
      (g.nodes.map (fun n => (n.id, n.lbl)), triples g.edges)))) =
    some [([(some "UBERON:0002470", some "autopod region"), (some "UBERON:0002102", some "forelimb"),
            (some "UBERON:0002101", some "limb"), (some "UBERON:0002398", some "manus")],
           uberonTriples)] := by decide +kernel

/-- The decoded README graph is basic (nodes and edges only). -/
theorem readmeUberon_basic :
    ((decodeDocument (readmeUberon "sub")).map (fun d => d.graphs.map Graph.isBasic)) =
      some [true] := by decide +kernel

/-- Encoding the decoded document and decoding again gives the same nodes and edges, and the
encoding is schema-valid. -/
theorem readmeUberon_roundtrip :
    ((decodeDocument (readmeUberon "sub")).map (fun d => validDocument (encodeDocument d))) =
      some true ∧
    ((decodeDocument (readmeUberon "sub")).bind (fun d => decodeDocument (encodeDocument d))).map
      (fun d => d.graphs.map (fun g => triples g.edges)) = some [uberonTriples] := by
  decide +kernel

/-! ## The same graph from OWL (mapping document, "Nodes", "Edges") -/

/-- rdfs:label. -/
def rdfsLabel : String := "http://www.w3.org/2000/01/rdf-schema#label"

/-- A label annotation assertion. -/
def labelAx (e l : String) : Axiom := .annotationAssertion e ⟨rdfsLabel, l, []⟩

/-- The Uberon fragment as OWL, with the README's compact identifiers: four classes, the
property `part_of`, labels, and the four SubClassOf axioms. -/
def uberonOnt : Ontology :=
  ⟨some "test", none, [],
   [.declaration .Class "UBERON:0002470", .declaration .Class "UBERON:0002102",
    .declaration .Class "UBERON:0002101", .declaration .Class "UBERON:0002398",
    .declaration .ObjectProperty "part_of",
    labelAx "UBERON:0002470" "autopod region", labelAx "UBERON:0002102" "forelimb",
    labelAx "UBERON:0002101" "limb", labelAx "UBERON:0002398" "manus",
    .subClassOf (.cls "UBERON:0002102") (.cls "UBERON:0002101") [],
    .subClassOf (.cls "UBERON:0002398") (.some (.named "part_of") (.cls "UBERON:0002102")) [],
    .subClassOf (.cls "UBERON:0002398") (.cls "UBERON:0002470") [],
    .subClassOf (.cls "UBERON:0002470") (.some (.named "part_of") (.cls "UBERON:0002101")) []]⟩

/-- The graph of the Uberon ontology. -/
def uberonGraph : Graph := (fromOwl oboVocab defaultConfig uberonOnt).1

/-- The mapping reproduces the README's edges, and its nodes with labels and type CLASS. -/
theorem uberon_fromOwl :
    triples uberonGraph.edges = uberonTriples ∧
    uberonGraph.nodes.map (fun n => (n.id, n.lbl, n.type)) =
      [(some "UBERON:0002470", some "autopod region", some .CLASS),
       (some "UBERON:0002102", some "forelimb", some .CLASS),
       (some "UBERON:0002101", some "limb", some .CLASS),
       (some "UBERON:0002398", some "manus", some .CLASS),
       (some "part_of", none, some .PROPERTY)] ∧
    (fromOwl oboVocab defaultConfig uberonOnt).2.length = 0 := by decide +kernel

/-- The graph's own node types fit the ontology, so the meaning theorems apply. -/
theorem uberon_fits : tyFits uberonGraph.typeOf uberonOnt = true := by decide +kernel

/-- Every axiom of the Uberon ontology is translated. -/
theorem uberon_all_translated : uberonOnt.axioms.all (translated oboVocab defaultConfig) = true := by
  decide +kernel

/-- Consequently the ontology and the graph have the same models. -/
theorem uberon_same_models (I : Interp) :
    uberonOnt.sat I ↔ uberonGraph.Holds I uberonGraph.typeOf :=
  fromOwl_same_models oboVocab defaultConfig uberonOnt I _ uberon_fits uberon_all_translated

/-- The README's reading of the edges: two `is_a` edges are SubClassOf axioms between named
classes, two `part_of` edges are `C SubClassOf part_of some D`. -/
theorem uberon_reading :
    (triples uberonGraph.edges).length = 4 ∧
    (uberonGraph.edges.filterMap (edgeAxiom uberonGraph.typeOf)).length = 4 := by decide +kernel

/-! ## README: the GO Meta example (YAML, shown here as the JSON value it denotes) -/

/-- The GO subset IRIs of the README example. -/
def goSubsets : List String :=
  ["http://purl.obolibrary.org/obo/go/subsets/nucleus#goantislim_grouping",
   "http://purl.obolibrary.org/obo/go/subsets/nucleus#gosubset_prok",
   "http://purl.obolibrary.org/obo/go/subsets/nucleus#goslim_pir",
   "http://purl.obolibrary.org/obo/go/subsets/nucleus#gocheck_do_not_annotate"]

/-- The definition text of the README example. -/
def goDef : String :=
  "Any constituent part of a cell, the basic structural and functional unit of all organisms."

/-- README, Meta example for GO:0044464 "cell part". -/
def goNodeJ : Json :=
  .obj [("id", .str "http://purl.obolibrary.org/obo/GO_0044464"),
    ("meta", .obj [
      ("definition", .obj [("val", .str goDef), ("xrefs", .arr [.str "GOC:jl"])]),
      ("subsets", .arr (goSubsets.map .str)),
      ("xrefs", .arr [.obj [("val", .str "NIF_Subcellular:sao628508602")]]),
      ("synonyms", .arr [
        .obj [("pred", .str "hasExactSynonym"), ("val", .str "cellular subcomponent"),
              ("xrefs", .arr [.str "NIF_Subcellular:sao628508602"])],
        .obj [("pred", .str "hasRelatedSynonym"), ("val", .str "protoplast"),
              ("xrefs", .arr [.str "GOC:mah"])]])]),
    ("type", .str "CLASS"), ("lbl", .str "cell part")]

/-- What a reader of the GO example must see: definition and its xref, subsets, xref,
synonyms with their predicates and xrefs, type and label. -/
structure Summary where
  id : Option String
  lbl : Option String
  type : Option NodeType
  definition : Option (Option String × List String)
  subsets : List String
  xrefs : List (Option String)
  synonyms : List (Option String × Option String × List String)
  deriving DecidableEq

/-- Summary of a node (see `Summary`; absent Meta gives empty members). -/
def nodeSummary (n : Node) : Summary :=
  let m := n.metaObj.getD Meta.empty
  ⟨n.id, n.lbl, n.type, m.definition.map (fun d => (d.val, d.xrefs)), m.subsets,
   m.xrefs.map (·.val), m.synonyms.map (fun s => (s.pred, s.val, s.xrefs))⟩

/-- The expected summary, read off the README example. -/
def goExpected : Summary :=
  ⟨some "http://purl.obolibrary.org/obo/GO_0044464", some "cell part", some NodeType.CLASS,
   some (some goDef, ["GOC:jl"]), goSubsets, [some "NIF_Subcellular:sao628508602"],
   [(some "hasExactSynonym", some "cellular subcomponent", ["NIF_Subcellular:sao628508602"]),
    (some "hasRelatedSynonym", some "protoplast", ["GOC:mah"])]⟩

theorem go_meta_valid :
    validDocument (.obj [("graphs", .arr [.obj [("nodes", .arr [goNodeJ])]])]) = true := by
  decide +kernel

theorem go_meta_decodes : nodeSummary (decodeNode goNodeJ) = goExpected := by decide +kernel

/-- The GO class as OWL annotations (OBO 1.4 vocabulary). -/
def goOnt : Ontology :=
  ⟨none, none, [],
   [.declaration .Class "http://purl.obolibrary.org/obo/GO_0044464",
    .annotationAssertion "http://purl.obolibrary.org/obo/GO_0044464"
      ⟨"http://purl.obolibrary.org/obo/IAO_0000115", goDef, [(oboInOwl "hasDbXref", "GOC:jl")]⟩] ++
   goSubsets.map (fun s => .annotationAssertion "http://purl.obolibrary.org/obo/GO_0044464"
      ⟨oboInOwl "inSubset", s, []⟩) ++
   [.annotationAssertion "http://purl.obolibrary.org/obo/GO_0044464"
      ⟨oboInOwl "hasDbXref", "NIF_Subcellular:sao628508602", []⟩,
    .annotationAssertion "http://purl.obolibrary.org/obo/GO_0044464"
      ⟨oboInOwl "hasExactSynonym", "cellular subcomponent",
       [(oboInOwl "hasDbXref", "NIF_Subcellular:sao628508602")]⟩,
    .annotationAssertion "http://purl.obolibrary.org/obo/GO_0044464"
      ⟨oboInOwl "hasRelatedSynonym", "protoplast", [(oboInOwl "hasDbXref", "GOC:mah")]⟩,
    labelAx "http://purl.obolibrary.org/obo/GO_0044464" "cell part"]⟩

/-- The mapping builds exactly the README's Meta object from the OWL annotations. -/
theorem go_fromOwl :
    ((fromOwl oboVocab defaultConfig goOnt).1.nodes.map nodeSummary) = [goExpected] := by
  decide +kernel

/-! ## Mapping document: logical definitions (examples/logicalDefinitionTest) -/

/-- OBO prefix. -/
def obo (s : String) : String := "http://purl.obolibrary.org/obo/" ++ s

/-- `intersection_of: UBERON:0002470` and `intersection_of: part_of UBERON:0002102` on manus
(logicalDefinitionTest.obo), as the OWL equivalence. -/
def ldOnt : Ontology :=
  ⟨none, none, [],
   [.equivalentClasses [.cls (obo "UBERON_0002398"),
      .inter [.cls (obo "UBERON_0002470"),
              .some (.named (obo "BFO_0000050")) (.cls (obo "UBERON_0002102"))]] []]⟩

/-- The logical definition axiom of logicalDefinitionTest.json. -/
theorem ld_fromOwl :
    ((fromOwl oboVocab defaultConfig ldOnt).1.logicalDefinitionAxioms.map (fun a =>
      (a.definedClassId, a.genusIds, a.restrictions))) =
    [(some (obo "UBERON_0002398"), [obo "UBERON_0002470"],
      [⟨some (obo "BFO_0000050"), some (obo "UBERON_0002102")⟩])] := by decide +kernel

/-- Operands in another order, or the equivalence written the other way round, give the same
logical definition. -/
theorem ld_order :
    ((fromOwl oboVocab defaultConfig ⟨none, none, [],
      [.equivalentClasses [.inter [.some (.named "P") (.cls "D"), .cls "G"], .cls "C"] []]⟩).1.logicalDefinitionAxioms.map (fun a => (a.definedClassId, a.genusIds, a.restrictions))) =
    [(some "C", ["G"], [⟨some "P", some "D"⟩])] := by decide +kernel

/-- "Where all variables refer to named entities": an anonymous filler blocks the rule and
the axiom is reported untranslated. -/
theorem ld_named_only :
    let o : Ontology := ⟨none, none, [],
      [.equivalentClasses [.cls "C", .inter [.cls "G",
        .some (.named "P") (.some (.named "Q") (.cls "D"))]] []]⟩
    (fromOwl oboVocab defaultConfig o).1.logicalDefinitionAxioms.length = 0 ∧
    (fromOwl oboVocab defaultConfig o).2.length = 1 := by decide +kernel

/-- The basic view drops the logical definition and keeps the edges. -/
theorem ld_toBasic :
    (fromOwl oboVocab defaultConfig ldOnt).1.toBasic.logicalDefinitionAxioms.length = 0 := by
  decide

/-! ## README: equivalence sets (examples/equivNodeSetTest) -/

/-- `equivalent_to: NCIT:C3088 {confidence="0.8", comments="foo bar"}` and
`equivalent_to: Orphanet:263413` on DOID:0001816. -/
def ensOnt : Ontology :=
  ⟨none, none, [],
   [.equivalentClasses [.cls (obo "DOID_0001816"), .cls (obo "NCIT_C3088")]
      [⟨oboInOwl "confidence", "0.8", []⟩, ⟨oboInOwl "comments", "foo bar", []⟩],
    .equivalentClasses [.cls (obo "DOID_0001816"), .cls (obo "Orphanet_263413")] []]⟩

/-- The two equivalent node sets of equivNodeSetTest.json: representative DOID:0001816, the two
node ids, the axiom annotations as basic property values on the first, no Meta on the second. -/
theorem ens_fromOwl :
    ((fromOwl oboVocab defaultConfig ensOnt).1.equivalentNodesSets.map (fun s =>
      (s.representativeNodeId, s.nodeIds,
       s.metaObj.map (fun m => m.basicPropertyValues.map (fun b => (b.pred, b.val)))))) =
    [(some (obo "DOID_0001816"), [obo "DOID_0001816", obo "NCIT_C3088"],
      some [(some (oboInOwl "confidence"), some "0.8"), (some (oboInOwl "comments"), some "foo bar")]),
     (some (obo "DOID_0001816"), [obo "DOID_0001816", obo "Orphanet_263413"], none)] := by
  decide +kernel

/-! ## Mapping document: RBox and ABox (examples/abox; `T:x` abbreviates
`http://purl.obolibrary.org/obo/T/x`) -/

/-- Part of abox.owl: classes, property hierarchy, inverses, chains, domains, individuals. -/
def aboxOnt : Ontology :=
  ⟨some "T:", none, [],
   [.declaration .Class "T:Person", .declaration .Class "T:Male", .declaration .Class "T:Female",
    .declaration .ObjectProperty "T:ancestor-of", .declaration .ObjectProperty "T:descendant-of",
    .declaration .ObjectProperty "T:parent-of", .declaration .ObjectProperty "T:child-of",
    .declaration .ObjectProperty "T:father-of", .declaration .ObjectProperty "T:mother-of",
    .declaration .ObjectProperty "T:sibling-of", .declaration .ObjectProperty "T:grandmother-of",
    .declaration .NamedIndividual "T:f1", .declaration .NamedIndividual "T:m1",
    .declaration .NamedIndividual "T:b",
    .subClassOf (.cls "T:Male") (.cls "T:Person") [],
    .subObjectPropertyOf (.named "T:parent-of") (.named "T:ancestor-of") [],
    .inverseObjectProperties (.named "T:descendant-of") (.named "T:ancestor-of") [],
    .objectPropertyDomain (.named "T:father-of") (.cls "T:Male") [],
    .objectPropertyDomain (.named "T:mother-of") (.cls "T:Female") [],
    .subPropertyChainOf [.named "T:child-of", .named "T:parent-of"] (.named "T:sibling-of") [],
    .subPropertyChainOf [.named "T:mother-of", .named "T:parent-of"] (.named "T:grandmother-of") [],
    .classAssertion (.cls "T:Male") "T:f1" [],
    .objectPropertyAssertion (.named "T:father-of") "T:f1" "T:b" []]⟩

/-- The abox graph. -/
def aboxGraph : Graph := (fromOwl oboVocab defaultConfig aboxOnt).1

theorem abox_edges :
    triples aboxGraph.edges =
      [(some "T:Male", some "is_a", some "T:Person"),
       (some "T:parent-of", some "subPropertyOf", some "T:ancestor-of"),
       (some "T:descendant-of", some "inverseOf", some "T:ancestor-of"),
       (some "T:f1", some "type", some "T:Male"),
       (some "T:f1", some "T:father-of", some "T:b")] := by decide +kernel

/-- Property chains as in abox.json (`sibling-of` from `child-of o parent-of`,
`grandmother-of` from `mother-of o parent-of`). -/
theorem abox_chains :
    aboxGraph.propertyChainAxioms.map (fun a => (a.predicateId, a.chainPredicateIds)) =
      [(some "T:sibling-of", ["T:child-of", "T:parent-of"]),
       (some "T:grandmother-of", ["T:mother-of", "T:parent-of"])] := by decide +kernel

/-- Domain axioms as in abox.json (`father-of` domain Male, `mother-of` domain Female). -/
theorem abox_domains :
    aboxGraph.domainRangeAxioms.map (fun a => (a.predicateId, a.domainClassIds, a.rangeClassIds)) =
      [(some "T:father-of", ["T:Male"], []), (some "T:mother-of", ["T:Female"], [])] := by
  decide +kernel

/-- Individuals and properties get node types INDIVIDUAL and PROPERTY / OBJECT. -/
theorem abox_node_types :
    (aboxGraph.nodes.find? (fun n => n.id == some "T:f1")).map (fun n => n.type) =
      some (some .INDIVIDUAL) ∧
    (aboxGraph.nodes.find? (fun n => n.id == some "T:father-of")).map
      (fun n => (n.type, n.propertyType)) = some (some .PROPERTY, some .OBJECT) := by
  decide +kernel

theorem abox_fits : tyFits aboxGraph.typeOf aboxOnt = true := by decide +kernel

theorem abox_all_translated : aboxOnt.axioms.all (translated oboVocab defaultConfig) = true := by
  decide +kernel

/-- Domain and range of one property go into one object (mapping document example). -/
theorem domain_range_grouped :
    let o : Ontology := ⟨none, none, [],
      [.objectPropertyDomain (.named "P") (.cls "D") [], .objectPropertyRange (.named "P") (.cls "R") []]⟩
    (fromOwl oboVocab defaultConfig o).1.domainRangeAxioms.map
      (fun a => (a.predicateId, a.domainClassIds, a.rangeClassIds)) =
      [(some "P", ["D"], ["R"])] := by decide +kernel

/-! ## Mapping document: universal and value restrictions, existential types, untranslated -/

/-- A small ontology with one axiom of each remaining pattern. -/
def patternOnt : Ontology :=
  ⟨none, none, [],
   [.declaration .Class "C", .declaration .Class "D", .declaration .NamedIndividual "I",
    .declaration .NamedIndividual "J",
    .subClassOf (.cls "C") (.all (.named "P") (.cls "D")) [],
    .subClassOf (.cls "C") (.hasValue (.named "P") "J") [],
    .classAssertion (.some (.named "P") (.cls "D")) "I" [],
    .negativeObjectPropertyAssertion (.named "P") "I" "J" [],
    .subClassOf (.cls "C") (.all (.inv "P") (.cls "D")) []]⟩

/-- "Note that universal restrictions are not added into the main graph": the `only` axiom
gives an `allValuesFromEdges` entry `C P D` of `P`; `P value J` and `I Types: P some D` give
edges (the rules marked UNIMPLEMETED); the negative assertion (TODO) and the universal over an
inverse property are left untranslated. -/
theorem patterns :
    let g := (fromOwl oboVocab defaultConfig patternOnt).1
    triples g.edges = [(some "C", some "P", some "J"), (some "I", some "P", some "D")] ∧
    g.domainRangeAxioms.map (fun a => (a.predicateId, triples a.allValuesFromEdges)) =
      [(some "P", [(some "C", some "P", some "D")])] ∧
    (fromOwl oboVocab defaultConfig patternOnt).2.length = 2 := by decide +kernel

/-- Without the UNIMPLEMETED rules (as the reference converter behaves) those two axioms are
untranslated instead. -/
theorem patterns_without_unimplemented :
    (fromOwl oboVocab ⟨List.head?, false⟩ patternOnt).1.edges.length = 0 ∧
    (fromOwl oboVocab ⟨List.head?, false⟩ patternOnt).2.length = 4 := by decide +kernel

/-- The node types tell the readings apart: the value-restriction edge reads back as
`C SubClassOf P value J`, the existential type edge as `I Types: P some D`. -/
theorem pattern_readings :
    let g := (fromOwl oboVocab defaultConfig patternOnt).1
    tyFits g.typeOf patternOnt = true ∧
    (g.edges.filterMap (edgeAxiom g.typeOf)).length = 2 := by decide +kernel

/-! ## Observations, stated -/

/-- Observation 6: four different OWL axioms give the same edge shape `X P Y`; without node
types the edge does not determine the axiom. -/
theorem same_edge_four_axioms :
    triples ([Axiom.subClassOf (.cls "X") (.some (.named "P") (.cls "Y")) [],
      .subClassOf (.cls "X") (.hasValue (.named "P") "Y") [],
      .objectPropertyAssertion (.named "P") "X" "Y" [],
      .classAssertion (.some (.named "P") (.cls "Y")) "X" []].filterMap
        (edgeOf oboVocab defaultConfig)) =
    [(some "X", some "P", some "Y"), (some "X", some "P", some "Y"),
     (some "X", some "P", some "Y"), (some "X", some "P", some "Y")] := by decide +kernel

/-- Observation 8: a property whose identifier is one of the bare words (here `type`) gives an
edge that reads back as a different axiom (a class assertion). -/
theorem builtin_word_clash :
    ((edgeOf oboVocab defaultConfig
        (.subClassOf (.cls "C") (.some (.named "type") (.cls "D")) [])).bind
      (edgeAxiom (fun _ => some .CLASS))).map (fun ax => match ax with
        | .classAssertion (.cls c) i _ => some (c, i) | _ => none) =
      some (some ("D", "C")) := by decide +kernel

/-! ## Obsoletion (examples/obsoletion_example) -/

/-- `X:2`, "obsolete x2", `is_obsolete: true`, `replaced_by: X:1`, namespace `x`. -/
def obsOnt : Ontology :=
  ⟨none, none, [],
   [.declaration .Class (obo "X_2"), labelAx (obo "X_2") "obsolete x2",
    .annotationAssertion (obo "X_2") ⟨obo "IAO_0100001", "X:1", []⟩,
    .annotationAssertion (obo "X_2") ⟨oboInOwl "hasOBONamespace", "x", []⟩,
    .annotationAssertion (obo "X_2") ⟨"http://www.w3.org/2002/07/owl#deprecated", "true", []⟩]⟩

/-- As in obsoletion_example.json: `deprecated: true`, the replacement and the namespace as
basic property values. -/
theorem obs_fromOwl :
    ((fromOwl oboVocab defaultConfig obsOnt).1.nodes.map (fun n => (n.lbl,
      n.metaObj.map (fun m => (m.deprecated, m.basicPropertyValues.map (fun b => (b.pred, b.val))))))) =
    [(some "obsolete x2", some (some true,
      [(some (obo "IAO_0100001"), some "X:1"), (some (oboInOwl "hasOBONamespace"), some "x")]))] := by
  decide +kernel

/-! ## Graph-level Meta, version, contexts -/

/-- basic.obo: `remark: test manus ontology` becomes an ontology annotation; with a version IRI
it becomes the graph Meta's `version` (mapping document: "a version field, correspondig to the
owl versionIRI"). -/
theorem graph_meta_version :
    ((fromOwl oboVocab defaultConfig ⟨some (obo "test.owl"), some (obo "test/2026.owl"),
        [⟨"http://www.w3.org/2000/01/rdf-schema#comment", "test manus ontology", []⟩], []⟩).1.metaObj.map
      (fun m => (m.comments, m.version))) =
    some (["test manus ontology"], some (obo "test/2026.owl")) := by decide +kernel

/-- A node Meta object with a `version` breaks the placement rule. -/
theorem version_placement :
    (GraphDocument.versionOnlyInGraphMeta ⟨none, none, [{ Graph.empty with
      nodes := [⟨some "A", none, none, none, some (Meta.mk none [] [] [] [] [] (some "v1") none)⟩] }]⟩)
      = false ∧
    (GraphDocument.versionOnlyInGraphMeta ⟨none, none, [{ Graph.empty with
      metaObj := some (Meta.mk none [] [] [] [] [] (some "v1") none) }]⟩) = true := by
  decide +kernel

/-- A toy expansion parameter: a context maps whole compact identifiers to IRIs (JSON-LD term
definitions); anything else is kept. -/
def toyEnv : CurieEnv where
  expand ctx s := match ctx with
    | some (.obj kvs) => match Json.lookup s kvs with | some (.str i) => i | _ => s
    | _ => s
  expand_none _ := rfl

/-- README: "The short forms in the above (e.g. UBERON:0002470 and part_of) are mapped to
unambiguous PURLs using a JSON-LD context"; the bare word `is_a` is kept. -/
theorem expand_example :
    let ctx : Json := .obj [("UBERON:0002102", .str (obo "UBERON_0002102")),
      ("UBERON:0002101", .str (obo "UBERON_0002101")), ("part_of", .str (obo "BFO_0000050"))]
    let g : Graph := { Graph.empty with edges :=
      [⟨some "UBERON:0002102", some "is_a", some "UBERON:0002101", none⟩,
       ⟨some "UBERON:0002102", some "part_of", some "UBERON:0002101", none⟩] }
    triples (GraphDocument.expandIds toyEnv ⟨some ctx, none, [g]⟩).graphs.head!.edges =
      [(some (obo "UBERON_0002102"), some "is_a", some (obo "UBERON_0002101")),
       (some (obo "UBERON_0002102"), some (obo "BFO_0000050"), some (obo "UBERON_0002101"))] := by
  decide +kernel

/-- Synonym clause of the mapping document (`synonym: "VAL" SCOPE [XREF1, ..., XREFn]`), for
the example `pred: "hasExactSynonym", val: "intracellular membrane-enclosed organelle",
xrefs: []`. -/
theorem synonym_example :
    let s : OboSynonym := ⟨"intracellular membrane-enclosed organelle", .EXACT, none, []⟩
    (s.toPV.pred, s.toPV.val, s.toPV.xrefs) =
      (some "hasExactSynonym", some "intracellular membrane-enclosed organelle", []) ∧
    (metaOfAnns oboVocab true none [s.toAnnotation]).synonyms.length = 1 := by decide +kernel

end Owl2Verify.SemWeb.Full.OboGraphs.Examples
