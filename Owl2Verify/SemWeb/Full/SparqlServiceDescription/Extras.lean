import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Usage

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000

/-! ## Further checks on the published vocabulary file and the document's prose -/

/-- The IRI of a term, by namespace concatenation. -/
example : (Iri.sd "Service").full = "http://www.w3.org/ns/sparql-service-description#Service" := by decide

/-- The published file contains only the five axiom kinds `rdf:type`, `rdfs:subPropertyOf`,
`rdfs:subClassOf`, `rdfs:domain`, `rdfs:range` (besides labels and comments): it contains no
`owl:Restriction`, no cardinality axiom.  Hence every "MUST" of 3.2.17, 3.3.8 and 3.3.9 is
prose only and is captured here by `usageOK`, not by the vocabulary. -/
theorem file_axiom_kinds :
    fileTriples.all (fun t => t.p == rdfType || t.p == .rdfs "subPropertyOf" ||
      t.p == .rdfs "subClassOf" || t.p == .rdfs "domain" || t.p == .rdfs "range") = true := by
  decide

/-- Property typing in the file: all 20 properties are `rdf:Property`; the document gives none. -/
theorem doc_gives_no_property_typing :
    docEntries.all (fun e => !e.types.contains (.rdf "Property")) = true := by decide

/-- 3.2.17 (domain and range of `sd:namedGraph`) and 3.2.16 (`sd:defaultGraph`) as stated in
the document, in one check. -/
theorem graph_structure_axioms :
    (docEntry? "namedGraph").map (fun e => (e.domain, e.range)) = some ([.sd "GraphCollection"], [.sd "NamedGraph"]) ∧
    (docEntry? "defaultGraph").map (fun e => (e.domain, e.range)) = some ([.sd "Dataset"], [.sd "Graph"]) ∧
    (docEntry? "graph").map (fun e => (e.domain, e.range)) = some ([.sd "NamedGraph"], [.sd "Graph"]) ∧
    (docEntry? "name").map (fun e => (e.domain, e.range)) = some ([.sd "NamedGraph"], []) := by
  decide

/-- 3.2.14 and 3.2.15: range of `sd:resultFormat` and `sd:inputFormat` is the class outside this vocabulary
`<http://www.w3.org/ns/formats/Format>`. -/
theorem format_ranges :
    (docEntry? "resultFormat").map (·.range) = some [.fmt "Format"] ∧
    (docEntry? "inputFormat").map (·.range) = some [.fmt "Format"] := by decide

/-- Derived consequence the document does not spell out: with `sd:Dataset` below
`sd:GraphCollection`, an `sd:namedGraph` triple from a Dataset is well-typed (3.2.17). -/
theorem dataset_namedGraph_wellTyped :
    InstanceOf (docTriples ++ [tr (.sd "ds") rdfType (.sd "Dataset")]) (.iri (.sd "ds")) (.sd "GraphCollection") := by
  have hsub : tr (.sd "Dataset") (.rdfs "subClassOf") (.sd "GraphCollection") ∈
      (docTriples ++ [tr (.sd "ds") rdfType (.sd "Dataset")]) := by decide
  have hty : tr (.sd "ds") rdfType (.sd "Dataset") ∈
      (docTriples ++ [tr (.sd "ds") rdfType (.sd "Dataset")]) := by decide
  exact Derives.rule (Derives.base hsub) (Derives.base hty) (by decide)


end Owl2Verify.SemWeb.Full.SparqlServiceDescription
