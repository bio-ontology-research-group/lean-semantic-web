import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example2

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000
/-- By the range axioms, `RDF_XML` is a `Format` (3.2.14), `ent:RDFS` an `sd:EntailmentRegime`
(3.2.3), `prof:RL` an `sd:EntailmentProfile` (3.2.6), and the service is an `sd:Service`, all
from the example graph with the document's vocabulary. -/
theorem example_typings :
    instOf docTriples exampleTurtle (.iri (.fmt "RDF_XML")) (.fmt "Format") = true ∧
    instOf docTriples exampleTurtle (.iri (.ent "RDFS")) (.sd "EntailmentRegime") = true ∧
    instOf docTriples exampleTurtle (.iri (.ent "RDFS")) (.sd "Feature") = true ∧
    instOf docTriples exampleTurtle (.iri (.prof "RL")) (.sd "EntailmentProfile") = true ∧
    instOf docTriples exampleTurtle (.iri (.sd "SPARQL11Query")) (.sd "Feature") = true ∧
    instOf docTriples exampleTurtle (.iri (.sd "DereferencesURIs")) (.sd "Feature") = true ∧
    instOf docTriples exampleTurtle (.bnode "ds") (.sd "GraphCollection") = true ∧
    instOf docTriples exampleTurtle (.iri (.other "http://example.org/Distance")) (.sd "Feature") = true := by
  decide +kernel

/-- Negative check: the service is not typed `sd:Dataset`, and `ent:RDFS` is not a `Language`. -/
theorem example_non_typings :
    instOf docTriples exampleTurtle (.bnode "svc") (.sd "Dataset") = false ∧
    instOf docTriples exampleTurtle (.iri (.ent "RDFS")) (.sd "Language") = false := by
  decide +kernel

/-- Violation checks: dropping `sd:name` breaks 3.2.17; dropping the default graph breaks 3.3.9;
an `sd:endpoint` literal breaks 3.2.1; two services with one endpoint break 3.2.1's inverse
functionality. -/
theorem usage_violations_detected :
    usageOK docTriples (exampleTurtle.filter (fun t => t.p != .sd "name")) = false ∧
    usageOK docTriples (exampleTurtle.filter (fun t => t.p != .sd "defaultGraph")) = false ∧
    usageOK docTriples (⟨.bnode "svc", .sd "endpoint", .lit "x" (.xsd "string")⟩ :: exampleTurtle) = false ∧
    usageOK docTriples (⟨.bnode "svc2", .sd "endpoint", .iri (.other exEndpoint)⟩ :: exampleTurtle) = false := by
  decide +kernel

/-! ## 2 and 5: Conformance -/

/-- 5 "The RDF content returned from dereferencing a service endpoint URL <service-endpoint-URL>
MUST include at least one triple matching: `?service sd:endpoint <service-endpoint-URL> .`" -/
def HasEndpointTriple (g : Graph) (ep : String) : Bool :=
  g.any (fun t => t.p == .sd "endpoint" && t.o == .iri (.other ep))

/-- 5, bullet 1: "MUST return RDF content when the service endpoint URL is accessed as described
in section 2" (with a successful status, see Observations); bullet 2: the content "MUST include at
least one triple matching `?service sd:endpoint <service-endpoint-URL>`"; bullet 3: "MUST make use
of the vocabulary defined in this document in accordance with the usage specified in section 3"
(`usageOK` for the vocabulary `voc`). -/
def Conformant (env : Env) (voc : Graph) (svc : SparqlService) : Prop :=
  ∀ r, IsDescriptionRequest svc.endpoint r →
    statusOk (svc.serve r).status = true ∧
    ∃ g, responseGraph env (svc.serve r) = some g ∧
      HasEndpointTriple g svc.endpoint = true ∧ usageOK voc g = true

/-- Conformance (MUST) implies the SHOULD of Section 2 for the RDF-media-type part: a conformant
service returns a parseable description to every description request. -/
theorem conformant_returns_description (env : Env) (voc : Graph) (svc : SparqlService)
    (h : Conformant env voc svc) : ReturnsDescription env svc := by
  intro r hr
  obtain ⟨hs, g, hg, _, _⟩ := h r hr
  refine ⟨hs, ?_, by simp [hg]⟩
  have := env.parse_only_rdf _ _ _ hg
  exact this

/-- A toy environment for the example: Turtle and RDF/XML are RDF media types; the "parser"
recognises two body tokens and returns the two example graphs.  (Real parsers are delegated.) -/
def toyEnv : Env where
  isRdfMediaType m := m == "text/turtle" || m == "application/rdf+xml"
  isRdfaHostMediaType _ := false
  parse m b :=
    if m == "text/turtle" && b == "TURTLE" then some exampleTurtle
    else if m == "application/rdf+xml" && b == "XML" then some exampleRdfXml
    else none
  parse_only_rdf := by
    intro m b g h
    left
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc.1]
    · split at h
      · rename_i _ hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp [hc.1]
      · cases h

/-- The example service: answers description requests with the Turtle graph, or with the RDF/XML
graph when the client accepts exactly `application/rdf+xml` (content negotiation, 2). -/
def exampleService : SparqlService where
  endpoint := exEndpoint
  serve r :=
    if r.accept = ["application/rdf+xml"] then ⟨200, "application/rdf+xml", "XML"⟩
    else ⟨200, "text/turtle", "TURTLE"⟩

/-- 5 for the example: the example service is conformant (relative to the toy parser and the
document's vocabulary), hence also returns descriptions (2). -/
theorem exampleService_conformant : Conformant toyEnv docTriples exampleService := by
  intro r _
  unfold exampleService
  by_cases h : r.accept = ["application/rdf+xml"]
  · simp only [h, if_true]
    refine ⟨by decide, exampleRdfXml, by decide, by decide, by decide⟩
  · simp only [h, if_false]
    refine ⟨by decide, exampleTurtle, by decide, by decide, by decide⟩

theorem exampleService_returns : ReturnsDescription toyEnv exampleService :=
  conformant_returns_description _ _ _ exampleService_conformant

/-- 2 content negotiation: the example service honours `Accept` for both media types it offers. -/
theorem exampleService_negotiates :
    NegotiatesContent exampleService ["text/turtle", "application/rdf+xml"] := by
  intro r m _ hm hacc
  unfold exampleService
  simp only [hacc]
  simp at hm
  rcases hm with rfl | rfl <;> decide

/-- Negative: a service answering with a non-RDF media type fails conformance. -/
theorem nonRdfService_not_conformant :
    ¬ Conformant toyEnv docTriples
        { endpoint := exEndpoint, serve := fun _ => ⟨200, "text/html", "<html/>"⟩ } := by
  intro h
  obtain ⟨_, g, hg, _⟩ := h ⟨Method.get, exEndpoint, none, []⟩ ⟨rfl, rfl, rfl⟩
  simp [responseGraph, toyEnv] at hg

/-- Negative: a service whose graph lacks the `sd:endpoint` triple fails 5 (bullet 2). -/
theorem no_endpoint_triple_fails : HasEndpointTriple (exampleTurtle.filter (fun t => t.p != .sd "endpoint")) exEndpoint = false := by
  decide

end Owl2Verify.SemWeb.Full.SparqlServiceDescription
