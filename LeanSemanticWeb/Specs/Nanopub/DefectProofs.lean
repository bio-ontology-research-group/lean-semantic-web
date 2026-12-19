import LeanSemanticWeb.Specs.Nanopub

/-!
  Defect statements for the Nanopub module (batch d14).
-/

namespace LeanSemanticWeb.Specs.Nanopub.DefectProofs
open LeanSemanticWeb.Specs.Nanopub

/-- The namespace as the prose of §4 prints it: "The namespace http://www.nanopub.org/nschema."
    (no `#`).  Own helper (the module uses the `#` form of the prefix declaration). -/
def proseNS : IRI := npcs% "http://www.nanopub.org/nschema"

/-- NANOPUB-O2, §4: the prose namespace and the declared prefix `np:` differ, so a term built
    from one is not the term built from the other (`np:Assertion` against the prose namespace
    plus `Assertion`), and the prose namespace is a proper prefix of the declared one. -/
theorem nanopub_o2_namespace_with_and_without_hash :
    proseNS ≠ npNS ∧ proseNS ++ npcs% "Assertion" ≠ npAssertion ∧
    npNS = proseNS ++ npcs% "#" := by
  decide +kernel

/-- Classes the ontology of §4 uses as classes: both sides of `rdfs:subClassOf`, and the objects
    of `rdfs:domain` and `rdfs:range`.  Own helper. -/
def usedClasses : List IRI :=
  (npOntology.flatMap fun t =>
    if t.p = rdfsSubClassOf then [t.s, t.o]
    else if t.p = rdfsDomain ∨ t.p = rdfsRange then [t.o] else []).eraseDups

/-- Classes the ontology declares: subjects of `rdf:type owl:Class`.  OWL 2 DL requires every
    class used to be declared (Structural Specification, §5.8 declarations). -/
def declaredClasses : List IRI :=
  npOntology.filterMap fun t => if t.p = rdfType ∧ t.o = owlClass then some t.s else none

/-- NANOPUB-O3, §4: of the classes the axioms use, only `np:Nanopublication` is declared an
    `owl:Class`; `np:Assertion`, `np:Provenance`, `np:PublicationInfo` and `rdfg:Graph` are used
    but undeclared (the helpers `usedClasses` and `declaredClasses` are this file's reading of
    the OWL 2 DL declaration requirement). -/
theorem nanopub_o3_graph_classes_undeclared :
    declaredClasses = [npNanopublication] ∧
    (usedClasses.filter fun c => !declaredClasses.contains c) =
      [npAssertion, rdfgGraph, npProvenance, npPublicationInfo] := by
  decide +kernel

end LeanSemanticWeb.Specs.Nanopub.DefectProofs
