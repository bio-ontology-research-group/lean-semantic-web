import Owl2Verify.SemWeb.Full.FhirRdf.Basics
import Owl2Verify.SemWeb.Full.FhirRdf.Model
import Owl2Verify.SemWeb.Full.FhirRdf.Serialize
import Owl2Verify.SemWeb.Full.FhirRdf.Examples
import Owl2Verify.SemWeb.Full.FhirRdf.Gaps
/-!
  Owl2Verify.SemWeb.Full.FhirRdf

  The FHIR RDF Representation page of HL7 FHIR R5 (v5.0.0, 26 March 2023,
  https://hl7.org/fhir/R5/rdf.html, section 2.1.6.6, Trial Use), with the parts of the
  Datatypes page (2.1.28.0.1) the RDF mapping needs:

  * `FhirRdf.Basics` — RDF model, FHIR RDF IRIs and media types, primitive types and their XSD
    types (Datatypes table, the 2.1.6.6.3.6 list, `fhir.shex`), lexical recognisers, the choice
    of `fhir:v` datatype as a parameter with two instances.
  * `FhirRdf.Model` — FHIR content as an element tree, prose well-formedness, the parameter
    environment, Appendix 1 (Concept IRI algorithm) and Appendix 2 (IRI stem rules and
    registration records).
  * `FhirRdf.Serialize` — the mapping to RDF (2.1.6.6.3.1 to 2.1.6.6.3.12), the focal-resource
    rule, a schema-driven reader, and general theorems (`serialize_literal_only_v`,
    `serialize_subjects`, `serialize_treeRoot_only_root`, `serialize_has_treeRoot`,
    `focal_serialize`).
  * `FhirRdf.Gaps` — a Turtle writer with literal escaping, the places of inline resources and
    of modifier extensions, the Datatypes SHOULD on strings, uri/url/canonical/markdown with the
    delegated standards as arguments, the pre-R5 RDF form of a value, the stem SHOULDs.
  * `FhirRdf.Examples` — every worked example of the page and of Appendix 1 and 2, with round
    trips, and the checks behind the observations.

  Coverage, limits and observations: audit/semweb/coverage/fhir-rdf.md.
-/

namespace Owl2Verify.SemWeb.Full.FhirRdf
end Owl2Verify.SemWeb.Full.FhirRdf
