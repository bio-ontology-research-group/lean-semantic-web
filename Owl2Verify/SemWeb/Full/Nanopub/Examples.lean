import Owl2Verify.SemWeb.Full.Nanopub.Trusty
/-!
  Owl2Verify.SemWeb.Full.Nanopub.Examples

  The worked examples of the Nanopublication Guidelines (§3 assertion, provenance, publication
  information and head graphs; the well-formed nanopublication of §5; the trusty version of §7),
  checked against the definitions of `Nanopub.Guidelines`, plus small negative cases.
-/

namespace Owl2Verify.SemWeb.Full.Nanopub.Examples

open Owl2Verify.SemWeb.Full.Nanopub

/-- A crude stand-in for URI validity (RFC 3986 is not modelled): the string contains a colon. -/
def simpleValidURI (u : IRI) : Bool := u.contains ':'

def ex (l : Str) : Term := .iri (npcs% "http://example.org/" ++ l)
def provP (l : Str) : Term := .iri (provNS ++ l)
def dctP (l : Str) : Term := .iri (dctNS ++ l)
def orcid (l : Str) : Term := .iri (npcs% "https://orcid.org/" ++ l)

/-- `"2020-07-10T10:20:22.382+02:00"^^xsd:dateTime` -/
def created : Term := .lit (.typed (npcs% "2020-07-10T10:20:22.382+02:00") (xsdNS ++ npcs% "dateTime"))

/-! ## §5 example ("This is an example of a well-formed nanopublication in TriG notation") -/

/-- `@prefix : <http://example.org/pub1/> .` -/
def pub1 : IRI := npcs% "http://example.org/pub1/"

def ids1 : Ids :=
  { N := pub1, H := pub1 ++ npcs% "Head", A := pub1 ++ npcs% "assertion",
    P := pub1 ++ npcs% "provenance", I := pub1 ++ npcs% "pubinfo" }

/-- §3 / §5: the assertion graph `ex:trastuzumab ex:is-indicated-for ex:breast-cancer .` -/
def assertion1 : Graph := [⟨ex (npcs% "trastuzumab"), ex (npcs% "is-indicated-for"), ex (npcs% "breast-cancer")⟩]

/-- §3: the second example assertion (three triples about BRCA1). -/
def assertion2 : Graph :=
  [ ⟨ex (npcs% "BRCA1-gene"), ex (npcs% "is-involved-in"), ex (npcs% "breast-cancer")⟩,
    ⟨ex (npcs% "BRCA1-gene"), ex (npcs% "encodes"), ex (npcs% "BRCA1-protein")⟩,
    ⟨ex (npcs% "BRCA1-protein"), ex (npcs% "is-expressed-in"), ex (npcs% "breast")⟩ ]

/-- §3 / §5: the provenance graph. -/
def provenance1 (x : Ids) (experiment : Term) : Graph :=
  [ ⟨.iri x.A, provP (npcs% "wasDerivedFrom"), experiment⟩,
    ⟨.iri x.A, provP (npcs% "wasAttributedTo"), orcid (npcs% "0000-0003-3934-0072")⟩ ]

/-- §3 / §5: the publication information graph. -/
def pubinfo1 (x : Ids) : Graph :=
  [ ⟨.iri x.N, dctP (npcs% "creator"), orcid (npcs% "0000-0003-0183-6910")⟩,
    ⟨.iri x.N, dctP (npcs% "created"), created⟩ ]

def np1 : Nanopublication :=
  { ids := ids1, assertion := assertion1,
    provenance := provenance1 ids1 (.iri (pub1 ++ npcs% "experiment")), pubinfo := pubinfo1 ids1 }

/-- The quads of the §5 example, in document order. -/
def Q1 : QuadSet := np1.toQuads

theorem Q1_length : Q1.length = 9 := by decide +kernel

/-- §5 example: the identifiers that criteria 3-6 single out are `:`, `:Head`, `:assertion`,
`:provenance`, `:pubinfo`. -/
theorem Q1_ids : candidateIds Q1 = some ids1 := by decide +kernel

/-- §5 example: it is well-formed (all ten criteria). -/
theorem Q1_wellFormed : WellFormed simpleValidURI Q1 :=
  (wellFormedB_iff _ _).mp (by decide +kernel)

/-- §5 example: it also meets the per-triple readings of criteria 9 and 10. -/
theorem Q1_each : Crit9Each Q1 ids1 ∧ Crit10Each Q1 ids1 := by
  unfold Crit9Each Crit10Each; decide +kernel

/-- §3: the example meets the MUST statements and the SHOULD statement (attribution `dct:creator`,
timestamp `dct:created`). -/
theorem Q1_basic : BasicElementsMust Q1 ids1 ∧ BasicElementsShould defaultVocab Q1 ids1 := by
  constructor <;> decide +kernel

/-- §6: the query template returns exactly the nine quads. -/
theorem Q1_query : queryTemplate Q1 ids1.N = Q1 := by decide +kernel

/-- `ofQuads` reads the parts back. -/
theorem Q1_roundtrip : (Nanopublication.ofQuads Q1 ids1).toQuads = Q1 := by decide +kernel

/-- §3 BRCA1 assertion in place of the first one: still well-formed. -/
theorem np2_wellFormed : WellFormed simpleValidURI { np1 with assertion := assertion2 }.toQuads :=
  (wellFormedB_iff _ _).mp (by decide +kernel)

/-! ## Negative cases -/

/-- Without the `np:hasProvenance` head triple the set is not well-formed (criterion 5). -/
theorem no_provenance_link :
    ¬ WellFormed simpleValidURI (Q1.filter fun q => q.p != .iri npHasProvenance) := by
  rw [← wellFormedB_iff]; decide +kernel

/-- A triple in the default graph violates criterion 2. -/
theorem default_graph_triple :
    ¬ WellFormed simpleValidURI (Q1 ++ [⟨ex (npcs% "a"), ex (npcs% "b"), ex (npcs% "c"), none⟩]) := by
  rw [← wellFormedB_iff]; decide +kernel

/-- A second `rdf:type np:Nanopublication` quad (here in the assertion graph) violates
criterion 3. -/
theorem second_type_quad :
    ¬ WellFormed simpleValidURI
      (Q1 ++ [⟨ex (npcs% "other"), .iri rdfType, .iri npNanopublication, some ids1.A⟩]) := by
  rw [← wellFormedB_iff]; decide +kernel

/-- A triple in a fifth graph violates criterion 8. -/
theorem fifth_graph :
    ¬ WellFormed simpleValidURI (Q1 ++ [⟨ex (npcs% "a"), ex (npcs% "b"), ex (npcs% "c"), some (pub1 ++ npcs% "x")⟩]) := by
  rw [← wellFormedB_iff]; decide +kernel

/-- Using the assertion URI as the provenance URI violates criterion 7. -/
theorem shared_uri :
    ¬ WellFormed simpleValidURI { np1 with ids := { ids1 with P := ids1.A } }.toQuads := by
  rw [← wellFormedB_iff]; decide +kernel

/-- §3 against §5 (Observation 5): a publication information graph with one triple about [N]
and one about another subject satisfies criterion 10, so the set is well-formed, but it breaks
the §3 MUST "the subject of the triples in the publicationInfo graph MUST be the nanopublication
URI". -/
def Q1sig : QuadSet :=
  Q1 ++ [⟨ex (npcs% "pub1/sig"), ex (npcs% "hasSignature"), .lit (.typed (npcs% "abc") (xsdNS ++ npcs% "string")),
          some ids1.I⟩]

theorem wellFormed_but_not_basic :
    WellFormed simpleValidURI Q1sig ∧ ¬ BasicElementsMust Q1sig ids1 := by
  refine ⟨(wellFormedB_iff _ _).mp (by decide +kernel), by decide +kernel⟩

/-- The §3 SHOULD is not part of well-formedness: without the `dct:created` triple the
example is still well-formed but no longer has a timestamp. -/
theorem wellFormed_without_timestamp :
    let Q := Q1.filter fun q => q.p != dctP (npcs% "created")
    WellFormed simpleValidURI Q ∧ ¬ BasicElementsShould defaultVocab Q ids1 := by
  refine ⟨(wellFormedB_iff _ _).mp (by decide +kernel), by decide +kernel⟩

/-- An empty assertion graph is allowed by §5 (no criterion asks for assertion triples). -/
theorem empty_assertion_wellFormed :
    WellFormed simpleValidURI { np1 with assertion := [] }.toQuads :=
  (wellFormedB_iff _ _).mp (by decide +kernel)

/-! ## §4 ontology applied to the example head -/

/-- In every model of the ontology and the head of the §5 example, `:assertion` is an
`np:Assertion` and an `rdfg:Graph` (instance of `wf_head_entails`). -/
theorem Q1_entails :
    EntailsType (graphOf Q1 ids1.H) (.iri ids1.A) npAssertion ∧
    EntailsType (graphOf Q1 ids1.H) (.iri ids1.A) rdfgGraph := by
  have h := wf_head_entails (v := simpleValidURI) (Q := Q1) (x := ids1) (by decide +kernel)
  exact ⟨h.2.1, h.2.2.2.2.1⟩

/-! ## §7 example ("after generating and attaching a trusty URI") -/

/-- `@prefix this: <http://example.org/pub1/RA-0Yc_l8rK3_Ts8y7kPuZvg6FqzaOSSq0yMSS9Sg4R9I> .` -/
def this6 : IRI := npcs% "http://example.org/pub1/RA-0Yc_l8rK3_Ts8y7kPuZvg6FqzaOSSq0yMSS9Sg4R9I"
/-- `@prefix sub: <...#> .` -/
def sub6 (l : Str) : IRI := this6 ++ '#' :: l

def ids6 : Ids :=
  { N := this6, H := sub6 (npcs% "Head"), A := sub6 (npcs% "assertion"),
    P := sub6 (npcs% "provenance"), I := sub6 (npcs% "pubinfo") }

/-- The §7 example, triples in document order (the head lists `np:hasAssertion` first and the
type last; provenance and publication information triples are swapped compared with §5). -/
def Q6 : QuadSet :=
  inGraph ids6.H
    [ ⟨.iri this6, .iri npHasAssertion, .iri ids6.A⟩, ⟨.iri this6, .iri npHasProvenance, .iri ids6.P⟩,
      ⟨.iri this6, .iri npHasPublicationInfo, .iri ids6.I⟩,
      ⟨.iri this6, .iri rdfType, .iri npNanopublication⟩ ] ++
  inGraph ids6.A assertion1 ++
  inGraph ids6.P
    [ ⟨.iri ids6.A, provP (npcs% "wasAttributedTo"), orcid (npcs% "0000-0003-3934-0072")⟩,
      ⟨.iri ids6.A, provP (npcs% "wasDerivedFrom"), .iri (sub6 (npcs% "experiment"))⟩ ] ++
  inGraph ids6.I
    [ ⟨.iri this6, dctP (npcs% "created"), created⟩,
      ⟨.iri this6, dctP (npcs% "creator"), orcid (npcs% "0000-0003-0183-6910")⟩ ]

theorem Q6_wellFormed : candidateIds Q6 = some ids6 ∧ WellFormed simpleValidURI Q6 :=
  ⟨by decide +kernel, (wellFormedB_iff _ _).mp (by decide +kernel)⟩

/-- The §7 nanopublication URI is a potential trusty URI with module RA. -/
theorem this6_potential :
    PotentialTrusty simpleValidURI this6 ∧ moduleOf (moduleId this6) = some .RA := by
  constructor <;> decide +kernel

end Owl2Verify.SemWeb.Full.Nanopub.Examples
