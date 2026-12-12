import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example1

/-!
# 3.4.9 registries in full, the document's own typing of their IRIs, the format SHOULD of
# 3.2.14 / 3.2.15, and exactness of the RDFS closure on the example

The three registry pages (saved as `src/ent.ttl`, `src/prof.ttl`, `src/formats.html`) are
transcribed triple by triple, except the FOAF block about the page author and the stylesheet
links, which say nothing about the registered IRIs.  The formats page is XHTML+RDFa; its triples
were extracted by hand (RDFa 1.1 initial context for the `dc:`, `owl:`, `rdfs:` prefixes).
-/

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000

/-- Dublin Core terms. -/
def dc (n : String) : Iri := .other ("http://purl.org/dc/terms/" ++ n)

/-- A plain literal (RDF 1.1: datatype `xsd:string`). -/
def plain (s : String) : Term := .lit s (.xsd "string")

/-- [ENTAILMENT] `http://www.w3.org/ns/entailment/` as published (Turtle form). -/
def entRegistryGraph : Graph :=
  [ tr (.ent "Entailment") rdfType (.rdfs "Class"),
    tr (.ent "Entailment") rdfType (.owl "Class"),
    ⟨.iri (.ent "Entailment"), dc "description", plain "This is a unique, top-level Class URI for various Semantic Web entailment regimes. Instances include Simple entailment, RDF, RDFS, and D entailments, entailments with Direct and RDF Based Semantics of OWL, and RIF entailment."⟩ ] ++
  entailmentRegimeNames.map (fun n => tr (.ent "Entailment") (.rdfs "seeAlso") (.ent n)) ++
  [ ⟨.iri (.ent "Overview.html"), dc "title", plain "Unique URIs for Entailment Regimes"⟩,
    tr (.ent "") rdfType (.owl "Ontology"),
    tr (.ent "") (dc "creator") (.other "http://www.ivan-herman.net/foaf#me"),
    ⟨.iri (.ent ""), dc "date", plain "2010-01-05"⟩,
    ⟨.iri (.ent ""), dc "description", plain "Unique URIs for Semantic Web Entailment Regimes"⟩,
    tr (.ent "") (.owl "versionIRI") (.ent ""),
    ⟨.iri (.ent ""), .owl "versionInfo", plain "2010-05-03 13:59:03"⟩ ]

/-- [OWL2PROF] `http://www.w3.org/ns/owl-profile/` as published (Turtle form). -/
def profRegistryGraph : Graph :=
  [ tr (.prof "Profile") rdfType (.rdfs "Class"),
    tr (.prof "Profile") rdfType (.owl "Class"),
    ⟨.iri (.prof "Profile"), dc "description", plain "a unique, top-level Class URI for the concept of OWL 2 Profiles. Instances for this Class represent the OWL 2 Profiles like DL, EL, QL, RL, and Full."⟩ ] ++
  owl2ProfileNames.map (fun n => tr (.prof "Profile") (.rdfs "seeAlso") (.prof n)) ++
  [ ⟨.iri (.ent "Overview.html"), dc "title", plain "Unique URIs for OWL Profiles"⟩,
    tr (.prof "") rdfType (.owl "Ontology"),
    tr (.prof "") (dc "creator") (.other "http://www.ivan-herman.net/foaf#me"),
    ⟨.iri (.prof ""), dc "date", plain "2011-12-06"⟩,
    ⟨.iri (.prof ""), dc "description", plain "Unique URIs for OWL 2 Profiles"⟩,
    ⟨.iri (.prof ""), .rdfs "comment", plain "Note that, strictly speaking, OWL DL and OWL Full are not referred to, formally, as “profiles” by the OWL 2 Profiles specification. However, “each profile is defined as a syntactic restriction of the OWL 2 Structural Specification, i.e., as a subset of the structural elements that can be used in a conforming ontology,…” (see the OWL 2 Document Overview). In this sense, and for practical purposes, including a URI for OWL DL and Full is correct. Indeed, OWL DL can be seen as a sytactic restriction of OWL that is particularly well suited for OWL 2 Direct Semantics, whereas OWL Full is a “profile” without any syntactic restriction, and is usually associated with the usage of the OWL 2 RDF-Based Semantics. Note also that there are no separate URIs for the 2004 version of OWL DL; OWL 2 DL, published in 2008 supersede that version. Nor is there a URI for OWL Lite."⟩,
    tr (.prof "") (.owl "versionIRI") (.prof ""),
    ⟨.iri (.prof ""), .owl "versionInfo", plain "2011-12-06 08:20:44"⟩ ]

/-- The registered format IRIs as the links of the saved formats page write them: `https://`
(the RDFa `rev="rdf:type"` list takes its objects from these `href`s). -/
def formatHrefIri (n : String) : Iri := .other ("https://www.w3.org/ns/formats/" ++ n)

/-- [FORMATS] `http://www.w3.org/ns/formats/`, RDFa extracted by hand. -/
def formatsRegistryGraph : Graph :=
  [ tr (.fmt "") rdfType (.owl "Ontology"),
    ⟨.iri (.fmt ""), dc "description", plain "Unique URIs for File Formats"⟩,
    tr (.fmt "Format") rdfType (.rdfs "Class"),
    tr (.fmt "Format") rdfType (.owl "Class"),
    ⟨.iri (.fmt "Format"), dc "description", plain "a unique, top-level Class URI for specific file formats. Media types do not uniquely identify file formats (eg, serialization formats for various abstract concepts), because not all specific cases do have distinct media types, instances in this class can be used instead for proper identification."⟩ ] ++
  formatNames.map (fun n => tr (formatHrefIri n) rdfType (.fmt "Format")) ++
  [ tr (.fmt "media_type") rdfType (.rdfs "Property"),
    tr (.fmt "media_type") rdfType (.owl "DatatypeProperty"),
    tr (.fmt "preferred_suffix") rdfType (.rdfs "Property"),
    tr (.fmt "preferred_suffix") rdfType (.owl "DatatypeProperty"),
    tr (.fmt "") (dc "creator") (.other "http://www.ivan-herman.net/foaf#me"),
    ⟨.iri (.fmt ""), dc "created", plain "2010-10-19"⟩,
    ⟨.iri (.fmt ""), dc "modified", plain "2014-12-23"⟩,
    ⟨.iri (.fmt ""), .owl "versionInfo", plain "2015-02-27 20:59:20"⟩,
    tr (.fmt "") (.owl "versionIRI") (.fmt "") ]

/-- The regime and profile IRIs of the registries are exactly the `rdfs:seeAlso` objects of the
registry classes; no registry page types them, not even as `ent:Entailment` / `prof:Profile`. -/
theorem registries_list_by_seeAlso :
    (entRegistryGraph.filter (fun t => t.s == .iri (.ent "Entailment") && t.p == .rdfs "seeAlso")).map (·.o)
      = entailmentRegimeNames.map (fun n => .iri (.ent n)) ∧
    (profRegistryGraph.filter (fun t => t.s == .iri (.prof "Profile") && t.p == .rdfs "seeAlso")).map (·.o)
      = owl2ProfileNames.map (fun n => .iri (.prof n)) ∧
    entRegistryGraph.all (fun t => t.p != rdfType || t.o != .iri (.ent "Entailment")) = true ∧
    profRegistryGraph.all (fun t => t.p != rdfType || t.o != .iri (.prof "Profile")) = true := by
  decide

/-- The formats page does type its formats (RDFa `rev="rdf:type"`), but, as saved, its links
are `https://` IRIs, so the `http://www.w3.org/ns/formats/...` IRIs used in service descriptions
are not typed by it (see Observations; immaterial, since 3.4.9 of the Service Description states
the typing itself). -/
theorem formats_page_types_https_iris :
    (formatsRegistryGraph.filter (fun t => t.p == rdfType && t.o == .iri (.fmt "Format"))).length = 23 ∧
    formatsRegistryGraph.contains (tr (formatHrefIri "Turtle") rdfType (.fmt "Format")) = true ∧
    formatsRegistryGraph.contains (tr (.fmt "Turtle") rdfType (.fmt "Format")) = false := by
  decide

/-- The profile page carries a `dc:title` for the ENTAILMENT page's `Overview.html` (a slip in
the registry page, see Observations), so the two pages give that one resource two titles. -/
theorem registry_title_clash :
    (entRegistryGraph ++ profRegistryGraph).filter
        (fun t => t.s == .iri (.ent "Overview.html") && t.p == dc "title") =
      [⟨.iri (.ent "Overview.html"), dc "title", plain "Unique URIs for Entailment Regimes"⟩,
       ⟨.iri (.ent "Overview.html"), dc "title", plain "Unique URIs for OWL Profiles"⟩] := by
  decide

/-! ### 3.4.9: the document's own typing of the registry IRIs -/

/-- The vocabulary as the document states it, including the 3.4.9 statements that the registry
IRIs are members of `sd:EntailmentRegime`, `sd:EntailmentProfile` and `formats:Format`. -/
def docVocabulary : Graph := docTriples ++ section349Claims

/-- With the document's 3.4.9 statements, every registered regime is an `sd:EntailmentRegime`
and an `sd:Feature`, every profile an `sd:EntailmentProfile` and `sd:Feature`, every format a
`formats:Format`, without being used in any description (review NSPP-28). -/
theorem docVocabulary_types_registry_iris :
    entailmentRegimeNames.all (fun n => instOf docVocabulary [] (.iri (.ent n)) (.sd "EntailmentRegime") &&
                                        instOf docVocabulary [] (.iri (.ent n)) (.sd "Feature")) = true ∧
    owl2ProfileNames.all (fun n => instOf docVocabulary [] (.iri (.prof n)) (.sd "EntailmentProfile") &&
                                   instOf docVocabulary [] (.iri (.prof n)) (.sd "Feature")) = true ∧
    formatNames.all (fun n => instOf docVocabulary [] (.iri (.fmt n)) (.fmt "Format")) = true := by
  decide +kernel

/-! ### 3.2.14 / 3.2.15: formats without a registered IRI -/

/-- 3.2.14, 3.2.15 "For formats that do not have an existing URI, the
<http://www.w3.org/ns/formats/media_type> and <http://www.w3.org/ns/formats/preferred_suffix>
properties defined in that document SHOULD be used to describe the format."  (A SHOULD, so not
part of `usageOK`.)  Reading: every object of `sd:resultFormat` / `sd:inputFormat` that is not a
registered format IRI has both a `formats:media_type` and a `formats:preferred_suffix` triple. -/
def unregisteredFormatsDescribed (g : Graph) : Bool :=
  g.all (fun t =>
    !(t.p == .sd "resultFormat" || t.p == .sd "inputFormat") ||
    formatNames.any (fun n => t.o == .iri (.fmt n)) ||
    (g.any (fun u => u.s == t.o && u.p == .fmt "media_type") &&
     g.any (fun u => u.s == t.o && u.p == .fmt "preferred_suffix")))

/-- The example uses only registered formats; an unregistered format passes only when described
by both properties. -/
theorem format_should_checks :
    unregisteredFormatsDescribed exampleTurtle = true ∧
    unregisteredFormatsDescribed
      (⟨.bnode "svc", .sd "resultFormat", .iri (.other "http://ex/fmt")⟩ :: exampleTurtle) = false ∧
    unregisteredFormatsDescribed
      ([⟨.bnode "svc", .sd "resultFormat", .iri (.other "http://ex/fmt")⟩,
        ⟨.iri (.other "http://ex/fmt"), .fmt "media_type", plain "application/x-ex"⟩,
        ⟨.iri (.other "http://ex/fmt"), .fmt "preferred_suffix", plain ".ex"⟩] ++ exampleTurtle) = true := by
  decide

/-! ### Exactness of the executable RDFS closure on the example -/

/-- The three-round closure of the example under the document's vocabulary is a fixpoint of the
rules and contains its input, so by `instOf_iff_of_closed` it is exactly the set of derivable
triples. -/
theorem example_closure_exact :
    (docTriples ++ exampleTurtle).all (fun t => (closureWith docTriples exampleTurtle).contains t) = true ∧
    closedUnder (closureWith docTriples exampleTurtle) = true := by
  decide +kernel

/-- Hence non-derivability is proved, not just non-membership: the service node is not an
`sd:Dataset` and `ent:RDFS` is not an `sd:Language` by RDFS reasoning from the example. -/
theorem example_not_derivable :
    ¬ InstanceOf (docTriples ++ exampleTurtle) (.bnode "svc") (.sd "Dataset") ∧
    ¬ InstanceOf (docTriples ++ exampleTurtle) (.iri (.ent "RDFS")) (.sd "Language") := by
  have h := instOf_iff_of_closed example_closure_exact.1 example_closure_exact.2
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have := (h _ _).mpr hd; revert this; decide +kernel
  · have := (h _ _).mpr hd; revert this; decide +kernel

end Owl2Verify.SemWeb.Full.SparqlServiceDescription
