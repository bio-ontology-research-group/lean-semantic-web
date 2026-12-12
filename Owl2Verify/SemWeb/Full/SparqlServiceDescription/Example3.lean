import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example2
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Traces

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
an `sd:endpoint` literal breaks 3.2.1.  (The first version had a fourth conjunct claiming that
two services with one endpoint break 3.2.1; that reading was wrong, see
`shared_endpoint_not_a_violation`.) -/
theorem usage_violations_detected :
    usageOK docTriples (exampleTurtle.filter (fun t => t.p != .sd "name")) = false ∧
    usageOK docTriples (exampleTurtle.filter (fun t => t.p != .sd "defaultGraph")) = false ∧
    usageOK docTriples (⟨.bnode "svc", .sd "endpoint", .lit "x" (.xsd "string")⟩ :: exampleTurtle) = false := by
  decide +kernel

/-- 3.2.1 `type: owl:InverseFunctionalProperty`, read as OWL (review NSPP-32): a second service
node with the example's endpoint does not violate the usage conditions; instead the rule
`prp-ifp` identifies the two nodes (`owl:sameAs`). -/
theorem shared_endpoint_not_a_violation :
    usageOK docTriples (⟨.bnode "svc2", .sd "endpoint", .iri (.other exEndpoint)⟩ :: exampleTurtle) = true ∧
    (ifpIdentifications docTriples
        (⟨.bnode "svc2", .sd "endpoint", .iri (.other exEndpoint)⟩ :: exampleTurtle)).contains
      ⟨.bnode "svc2", owlSameAs, .bnode "svc"⟩ = true ∧
    ifpIdentifications docTriples exampleTurtle = [] := by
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
returns the hand-parsed graph of the example for each of the two media types (it does not read
the body; real parsers are delegated). -/
def toyEnv : Env where
  isRdfMediaType m := m == "text/turtle" || m == "application/rdf+xml"
  isRdfaHostMediaType _ := false
  parse m _ :=
    if m == "text/turtle" then some exampleTurtle
    else if m == "application/rdf+xml" then some exampleRdfXml
    else none
  parse_only_rdf := by
    intro m b g h
    left
    split at h
    · rename_i hc
      simp only [beq_iff_eq] at hc
      simp [hc]
    · split at h
      · rename_i _ hc
        simp only [beq_iff_eq] at hc
        simp [hc]
      · cases h

/-- The example service of Section 4: it negotiates between RDF/XML and Turtle (RFC 2616
`Accept` preferences, `negotiatingService`), answering RDF/XML when no `Accept` header is sent
(trace 4.1) and Turtle to `Accept: text/turtle` (trace 4.2), with the document's bodies.
(Corrected in the completion pass: the first version answered Turtle when no `Accept` header was
sent, which contradicts trace 4.1.) -/
def exampleService : SparqlService :=
  negotiatingService exEndpoint exampleOffered "application/rdf+xml" exampleBody

/-- 5 for the example: the example service is conformant (relative to the toy parser and the
document's vocabulary), hence also returns descriptions (2). -/
theorem exampleService_conformant : Conformant toyEnv docTriples exampleService := by
  intro r _
  simp only [exampleService, negotiatingService]
  cases hb : bestOf (qualityOf (acceptItems r)) exampleOffered with
  | none => exact ⟨by decide, exampleRdfXml, by decide, by decide, by decide +kernel⟩
  | some m =>
    have hm := (bestOf_spec _ _ m hb).1
    simp only [exampleOffered, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨by decide, exampleRdfXml, by decide, by decide, by decide +kernel⟩
    · exact ⟨by decide, exampleTurtle, by decide, by decide, by decide +kernel⟩

theorem exampleService_returns : ReturnsDescription toyEnv exampleService :=
  conformant_returns_description _ _ _ exampleService_conformant

/-- 2 content negotiation: the example service honours `Accept` for both media types it offers. -/
theorem exampleService_negotiates :
    NegotiatesContent exampleService ["text/turtle", "application/rdf+xml"] := by
  intro r m _ hm hacc
  simp only [exampleService, negotiatingService, acceptItems, hacc]
  simp at hm
  rcases hm with rfl | rfl <;> decide

/-- 2 content negotiation with RFC 2616 preferences (q-values, wildcards). -/
theorem exampleService_negotiatesQ : NegotiatesContentQ exampleService exampleOffered :=
  negotiatingService_negotiatesQ _ _ _ _

/-- 4.1 and 4.2: the example service reproduces both traces of the document: to the request of
4.1 it answers with the status, `Content-Type` and body of the 4.1 response, and likewise for 4.2. -/
theorem exampleService_traces :
    exampleService.serve trace41Request.toRequest = trace41Response.toResponse ∧
    exampleService.serve trace42Request.toRequest = trace42Response.toResponse := by
  constructor <;> rfl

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
