import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Usage

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000

/-! ## 3.4.9 Other Instances: the three registries the document refers to

The document refers to "Unique URIs for Semantic Web Entailment Regimes [ENTAILMENT]", "Unique
URIs for OWL 2 Profiles [OWL2PROF]" and "Unique URIs for File Formats [FORMATS]".  Only the
IRIs themselves matter to this document, so only the lists of registered IRIs are transcribed
(saved copies in `src/ent.ttl`, `src/prof.ttl`, `src/formats.html`; the registries are living
pages, the format list is as of its page date 2014-12-23 / 2015-02-27). -/

/-- [ENTAILMENT] local names: `ent:Simple`, `RDF`, `RDFS`, `D`, `OWL-Direct`, `OWL-RDF-Based`,
`RIF` (the page's `rdfs:seeAlso` list of `ent:Entailment`). -/
def entailmentRegimeNames : List String :=
  ["D", "OWL-Direct", "OWL-RDF-Based", "RDF", "RDFS", "RIF", "Simple"]

/-- [OWL2PROF] local names: `prof:DL`, `EL`, `Full`, `QL`, `RL`. -/
def owl2ProfileNames : List String := ["DL", "EL", "Full", "QL", "RL"]

/-- [FORMATS] registered format IRIs (local names under `http://www.w3.org/ns/formats/`). -/
def formatNames : List String :=
  ["JSON-LD", "N3", "N-Triples", "N-Quads", "LD_Patch", "microdata", "OWL_XML", "OWL_Functional",
   "OWL_Manchester", "POWDER", "POWDER-S", "PROV-N", "PROV-XML", "RDFa", "RDF_JSON", "RDF_XML",
   "RIF_XML", "SPARQL_Results_XML", "SPARQL_Results_JSON", "SPARQL_Results_CSV",
   "SPARQL_Results_TSV", "Turtle", "TriG"]

/-- Part of what the published registries state: the entailment page states
`ent:Entailment a rdfs:Class` and `ent:Entailment rdfs:seeAlso ent:X` for each regime; the profile
page `prof:Profile` likewise.  (The full transcription of the three pages is `entRegistryGraph`,
`profRegistryGraph`, `formatsRegistryGraph` in `Registries.lean`.) -/
def registryTriples : Graph :=
  [tr (.ent "Entailment") rdfType (.rdfs "Class"), tr (.prof "Profile") rdfType (.rdfs "Class")] ++
  entailmentRegimeNames.map (fun n => tr (.ent "Entailment") (.rdfs "seeAlso") (.ent n)) ++
  owl2ProfileNames.map (fun n => tr (.prof "Profile") (.rdfs "seeAlso") (.prof n))

/-- 3.4.9 as the document states it: "Unique URIs for Semantic Web Entailment Regimes (members of
the class sd:EntailmentRegime ...)", "Unique URIs for OWL 2 Profiles (members of the class
sd:EntailmentProfile ...)", "Unique URIs for File Formats (members of the class
<http://www.w3.org/ns/formats/Format> ...)".  These typings are statements OF THE SERVICE
DESCRIPTION DOCUMENT (review NSPP-28); `docVocabulary` adds them to the document's vocabulary. -/
def section349Claims : Graph :=
  entailmentRegimeNames.map (fun n => tr (.ent n) rdfType (.sd "EntailmentRegime")) ++
  owl2ProfileNames.map (fun n => tr (.prof n) rdfType (.sd "EntailmentProfile")) ++
  formatNames.map (fun n => tr (.fmt n) rdfType (.fmt "Format"))

/-- Counts: 7 regimes, 5 profiles, 23 formats. -/
theorem registry_counts :
    entailmentRegimeNames.length = 7 ∧ owl2ProfileNames.length = 5 ∧ formatNames.length = 23 := by
  decide

/-- A fact about the registry pages, not a gap in the Service Description: the entailment and
profile registries do not repeat the `sd:` typings (no triple of `section349Claims` for regimes or
profiles is in `registryTriples`).  They need not: 3.4.9 of the Service Description itself states
the membership (review NSPP-28 refuted the earlier reading of this as a defect), see
`docVocabulary_types_registry_iris`. -/
theorem registries_do_not_assert_sd_membership :
    (section349Claims.take 12).all (fun t => !(registryTriples.contains t)) = true := by decide

/-! ## 4 The example (informative)

The document's example is one RDF graph written twice.  Blank nodes are named identically in
both serialisations (`svc`, `ds`, `dg`, `ng`, `gg`); RDF/XML and Turtle parsing themselves are
delegated, so the two graphs below are the hand-parsed results. -/

/-- IRI of the example endpoint. -/
def exEndpoint : String := "http://www.example/sparql/"

/-- `void:triples`. -/
def voidTriples : Iri := .other "http://rdfs.org/ns/void#triples"

/-- An integer literal. -/
def intLit (n : String) : Term := .lit n (.xsd "integer")

/-- 4.2: the Turtle service description. -/
def exampleTurtle : Graph :=
  [ ⟨.bnode "svc", rdfType, .iri (.sd "Service")⟩,
    ⟨.bnode "svc", .sd "endpoint", .iri (.other exEndpoint)⟩,
    ⟨.bnode "svc", .sd "supportedLanguage", .iri (.sd "SPARQL11Query")⟩,
    ⟨.bnode "svc", .sd "resultFormat", .iri (.fmt "RDF_XML")⟩,
    ⟨.bnode "svc", .sd "resultFormat", .iri (.fmt "Turtle")⟩,
    ⟨.bnode "svc", .sd "extensionFunction", .iri (.other "http://example.org/Distance")⟩,
    ⟨.bnode "svc", .sd "feature", .iri (.sd "DereferencesURIs")⟩,
    ⟨.bnode "svc", .sd "defaultEntailmentRegime", .iri (.ent "RDFS")⟩,
    ⟨.bnode "svc", .sd "defaultDataset", .bnode "ds"⟩,
    ⟨.bnode "ds", rdfType, .iri (.sd "Dataset")⟩,
    ⟨.bnode "ds", .sd "defaultGraph", .bnode "dg"⟩,
    ⟨.bnode "dg", rdfType, .iri (.sd "Graph")⟩,
    ⟨.bnode "dg", voidTriples, intLit "100"⟩,
    ⟨.bnode "ds", .sd "namedGraph", .bnode "ng"⟩,
    ⟨.bnode "ng", rdfType, .iri (.sd "NamedGraph")⟩,
    ⟨.bnode "ng", .sd "name", .iri (.other "http://www.example/named-graph")⟩,
    ⟨.bnode "ng", .sd "entailmentRegime", .iri (.ent "OWL-RDF-Based")⟩,
    ⟨.bnode "ng", .sd "supportedEntailmentProfile", .iri (.prof "RL")⟩,
    ⟨.bnode "ng", .sd "graph", .bnode "gg"⟩,
    ⟨.bnode "gg", rdfType, .iri (.sd "Graph")⟩,
    ⟨.bnode "gg", voidTriples, intLit "2000"⟩,
    ⟨.iri (.other "http://example.org/Distance"), rdfType, .iri (.sd "Function")⟩ ]

/-- 4.1: the RDF/XML service description, parsed by hand: typed nodes (`sd:Service`, `sd:Dataset`,
nested `sd:Function rdf:about`, ...) give `rdf:type` triples, `rdf:resource` attributes give IRI
objects, nested node elements give blank-node objects, `rdf:datatype` gives the literal's
datatype. -/
def exampleRdfXml : Graph :=
  [ ⟨.bnode "svc", rdfType, .iri (.sd "Service")⟩,
    ⟨.bnode "svc", .sd "endpoint", .iri (.other "http://www.example/sparql/")⟩,
    ⟨.bnode "svc", .sd "supportedLanguage", .iri (.sd "SPARQL11Query")⟩,
    ⟨.bnode "svc", .sd "resultFormat", .iri (.fmt "RDF_XML")⟩,
    ⟨.bnode "svc", .sd "resultFormat", .iri (.fmt "Turtle")⟩,
    ⟨.bnode "svc", .sd "feature", .iri (.sd "DereferencesURIs")⟩,
    ⟨.bnode "svc", .sd "defaultEntailmentRegime", .iri (.ent "RDFS")⟩,
    ⟨.bnode "svc", .sd "extensionFunction", .iri (.other "http://example.org/Distance")⟩,
    ⟨.iri (.other "http://example.org/Distance"), rdfType, .iri (.sd "Function")⟩,
    ⟨.bnode "svc", .sd "defaultDataset", .bnode "ds"⟩,
    ⟨.bnode "ds", rdfType, .iri (.sd "Dataset")⟩,
    ⟨.bnode "ds", .sd "defaultGraph", .bnode "dg"⟩,
    ⟨.bnode "dg", rdfType, .iri (.sd "Graph")⟩,
    ⟨.bnode "dg", voidTriples, .lit "100" (.xsd "integer")⟩,
    ⟨.bnode "ds", .sd "namedGraph", .bnode "ng"⟩,
    ⟨.bnode "ng", rdfType, .iri (.sd "NamedGraph")⟩,
    ⟨.bnode "ng", .sd "name", .iri (.other "http://www.example/named-graph")⟩,
    ⟨.bnode "ng", .sd "entailmentRegime", .iri (.ent "OWL-RDF-Based")⟩,
    ⟨.bnode "ng", .sd "supportedEntailmentProfile", .iri (.prof "RL")⟩,
    ⟨.bnode "ng", .sd "graph", .bnode "gg"⟩,
    ⟨.bnode "gg", rdfType, .iri (.sd "Graph")⟩,
    ⟨.bnode "gg", voidTriples, .lit "2000" (.xsd "integer")⟩ ]

/-- 4: the two serialisations of the example denote the same graph. -/
theorem example_serialisations_agree : sameSet exampleTurtle exampleRdfXml = true := by decide

/-- 4 prose: "The service will dereference URLs ... supports the SPARQL 1.1 Query language ...
supports both the RDF/XML and Turtle serialization formats ... supports the
http://example.org/Distance extension function ... a dataset with a default graph and one named
graph".  Checked as graph facts. -/
theorem example_prose :
    exampleTurtle.contains ⟨.bnode "svc", .sd "feature", .iri (.sd "DereferencesURIs")⟩ = true ∧
    exampleTurtle.contains ⟨.bnode "svc", .sd "supportedLanguage", .iri (.sd "SPARQL11Query")⟩ = true ∧
    exampleTurtle.contains ⟨.bnode "svc", .sd "resultFormat", .iri (.fmt "RDF_XML")⟩ = true ∧
    exampleTurtle.contains ⟨.bnode "svc", .sd "resultFormat", .iri (.fmt "Turtle")⟩ = true ∧
    exampleTurtle.contains ⟨.bnode "svc", .sd "extensionFunction", .iri (.other "http://example.org/Distance")⟩ = true ∧
    (exampleTurtle.filter (fun t => t.p == .sd "namedGraph")).length = 1 ∧
    (exampleTurtle.filter (fun t => t.p == .sd "defaultGraph")).length = 1 ∧
    exampleTurtle.contains ⟨.bnode "dg", voidTriples, intLit "100"⟩ = true ∧
    exampleTurtle.contains ⟨.bnode "gg", voidTriples, intLit "2000"⟩ = true := by
  decide

/-- 4 prose, "the graph named http://www.example/named-graph ... supports OWL2 RL entailment":
in the graph the regime is `ent:OWL-RDF-Based` and the profile `prof:RL`.  This pair is exactly
the encoding SPARQL 1.1 Entailment Regimes 6.4.4 prescribes for OWL 2 RL (review NSPP-29); the
prose is its informal summary.  Both IRIs are in the registries. -/
theorem example_owl2rl_is_regime_plus_profile :
    exampleTurtle.contains ⟨.bnode "ng", .sd "entailmentRegime", .iri (.ent "OWL-RDF-Based")⟩ = true ∧
    exampleTurtle.contains ⟨.bnode "ng", .sd "supportedEntailmentProfile", .iri (.prof "RL")⟩ = true ∧
    "OWL-RDF-Based" ∈ entailmentRegimeNames ∧ "RL" ∈ owl2ProfileNames ∧ "RDFS" ∈ entailmentRegimeNames ∧
    "RDF_XML" ∈ formatNames ∧ "Turtle" ∈ formatNames := by
  decide


end Owl2Verify.SemWeb.Full.SparqlServiceDescription
