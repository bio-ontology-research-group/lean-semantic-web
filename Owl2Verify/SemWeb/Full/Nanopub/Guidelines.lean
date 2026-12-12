import Owl2Verify.SemWeb.Full.Nanopub.Rdf
/-!
  Owl2Verify.SemWeb.Full.Nanopub.Guidelines

  Nanopublication Guidelines (community working draft, https://nanopub.net/guidelines/working_draft/,
  page last modified 10 December 2026), Sections 1 to 5:

  * §1 Introduction and §3 Basic Elements: the three parts and the head graph, the MUST and
    SHOULD statements on the provenance and publication-information graphs;
  * §4 Nanopublication Ontology: the thirteen axioms as data, with a semantics for the four
    axiom forms used (class declaration, sub-class, functional property, domain, range);
  * §5 Well-formed Nanopublications: the ten criteria, one `Prop` each, and a decision procedure
    proved equivalent to them;
  * §6 Query Template: the SPARQL query transcribed as a relation on quads and an executable
    filter, and the proof that it returns every quad of a well-formed nanopublication.

  §7 (Integrity Key) is in `Nanopub.Trusty`.
-/

namespace Owl2Verify.SemWeb.Full.Nanopub

/-! ## Vocabulary -/

/-- §4 "The namespace http://www.nanopub.org/nschema." The prefix declaration uses
`http://www.nanopub.org/nschema#` (see Observation 2 of the coverage file). -/
def npNS : IRI := npcs% "http://www.nanopub.org/nschema#"
def rdfNS : IRI := npcs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNS : IRI := npcs% "http://www.w3.org/2000/01/rdf-schema#"
def owlNS : IRI := npcs% "http://www.w3.org/2002/07/owl#"
def rdfgNS : IRI := npcs% "http://www.w3.org/2004/03/trix/rdfg-1/"
def provNS : IRI := npcs% "http://www.w3.org/ns/prov#"
def dctNS : IRI := npcs% "http://purl.org/dc/terms/"
def xsdNS : IRI := npcs% "http://www.w3.org/2001/XMLSchema#"
def pavNS : IRI := npcs% "http://purl.org/pav/"

def rdfType : IRI := rdfNS ++ npcs% "type"
def rdfsSubClassOf : IRI := rdfsNS ++ npcs% "subClassOf"
def rdfsDomain : IRI := rdfsNS ++ npcs% "domain"
def rdfsRange : IRI := rdfsNS ++ npcs% "range"
def owlClass : IRI := owlNS ++ npcs% "Class"
def owlFunctionalProperty : IRI := owlNS ++ npcs% "FunctionalProperty"
def rdfgGraph : IRI := rdfgNS ++ npcs% "Graph"

/-- §4 `np:Nanopublication`. -/
def npNanopublication : IRI := npNS ++ npcs% "Nanopublication"
/-- §4 `np:Assertion`. -/
def npAssertion : IRI := npNS ++ npcs% "Assertion"
/-- §4 `np:Provenance`. -/
def npProvenance : IRI := npNS ++ npcs% "Provenance"
/-- §4 `np:PublicationInfo`. -/
def npPublicationInfo : IRI := npNS ++ npcs% "PublicationInfo"
/-- §4 `np:hasAssertion`. -/
def npHasAssertion : IRI := npNS ++ npcs% "hasAssertion"
/-- §4 `np:hasProvenance`. -/
def npHasProvenance : IRI := npNS ++ npcs% "hasProvenance"
/-- §4 `np:hasPublicationInfo`. -/
def npHasPublicationInfo : IRI := npNS ++ npcs% "hasPublicationInfo"

/-! ## §4 Nanopublication Ontology -/

/-- An ontology statement: an RDF triple of IRIs. -/
structure OntTriple where
  s : IRI
  p : IRI
  o : IRI
  deriving DecidableEq, Repr

/-- §4, the thirteen statements of the ontology, in document order. -/
def npOntology : List OntTriple :=
  [ ⟨npNanopublication, rdfType, owlClass⟩,                  -- np:Nanopublication rdf:type owl:Class.
    ⟨npAssertion, rdfsSubClassOf, rdfgGraph⟩,                 -- np:Assertion rdfs:subClassOf rdfg:Graph.
    ⟨npProvenance, rdfsSubClassOf, rdfgGraph⟩,                -- np:Provenance rdfs:subClassOf rdfg:Graph.
    ⟨npPublicationInfo, rdfsSubClassOf, rdfgGraph⟩,           -- np:PublicationInfo rdfs:subClassOf rdfg:Graph.
    ⟨npHasAssertion, rdfType, owlFunctionalProperty⟩,         -- np:hasAssertion a owl:FunctionalProperty.
    ⟨npHasAssertion, rdfsDomain, npNanopublication⟩,          -- np:hasAssertion rdfs:domain np:Nanopublication.
    ⟨npHasAssertion, rdfsRange, npAssertion⟩,                 -- np:hasAssertion rdfs:range np:Assertion.
    ⟨npHasProvenance, rdfType, owlFunctionalProperty⟩,
    ⟨npHasProvenance, rdfsDomain, npNanopublication⟩,
    ⟨npHasProvenance, rdfsRange, npProvenance⟩,
    ⟨npHasPublicationInfo, rdfType, owlFunctionalProperty⟩,
    ⟨npHasPublicationInfo, rdfsDomain, npNanopublication⟩,
    ⟨npHasPublicationInfo, rdfsRange, npPublicationInfo⟩ ]

theorem npOntology_length : npOntology.length = 13 := by decide

/-- An interpretation of the ontology's vocabulary over RDF terms: class extensions and property
extensions. (A fragment semantics: the domain is the set of terms, so distinct IRIs denote
distinct things; see the coverage file.) -/
structure Interp where
  cext : IRI → Term → Prop
  pext : IRI → Term → Term → Prop

/-- Satisfaction of one ontology statement, for the four statement forms used in §4 (OWL 2
RDF-Based / RDFS meaning of `owl:Class`, `rdfs:subClassOf`, `owl:FunctionalProperty`,
`rdfs:domain`, `rdfs:range`). Other forms impose no condition. -/
def Interp.satAxiom (I : Interp) (a : OntTriple) : Prop :=
  if a.p = rdfType ∧ a.o = owlClass then True
  else if a.p = rdfsSubClassOf then ∀ x, I.cext a.s x → I.cext a.o x
  else if a.p = rdfType ∧ a.o = owlFunctionalProperty then
    ∀ x y z, I.pext a.s x y → I.pext a.s x z → y = z
  else if a.p = rdfsDomain then ∀ x y, I.pext a.s x y → I.cext a.o x
  else if a.p = rdfsRange then ∀ x y, I.pext a.s x y → I.cext a.o y
  else True

/-- `I` is a model of the ontology. -/
def Interp.satOntology (I : Interp) : Prop := ∀ a ∈ npOntology, I.satAxiom a

/-- `I` satisfies a graph: every triple holds; an `rdf:type` triple puts its subject into the
class extension. -/
def Interp.satGraph (I : Interp) (G : Graph) : Prop :=
  ∀ t ∈ G, match t.p with
    | .iri p => I.pext p t.s t.o ∧ (p = rdfType → ∀ c, t.o = .iri c → I.cext c t.s)
    | _ => True

/-- Entailment of a class membership by a graph together with the ontology. -/
def EntailsType (G : Graph) (x : Term) (c : IRI) : Prop :=
  ∀ I : Interp, I.satOntology → I.satGraph G → I.cext c x

/-! ## §5 Well-formed Nanopublications -/

/-- The five identifiers of a nanopublication: [N] nanopublication URI, [H] head URI,
[A] assertion URI, [P] provenance URI, [I] publication information URI. -/
structure Ids where
  N : IRI
  H : IRI
  A : IRI
  P : IRI
  I : IRI
  deriving DecidableEq, Repr

/-- "exactly one quad of the form ...": exactly one quad of `Q` matches the Boolean form `f`. -/
abbrev Unique (Q : QuadSet) (f : Quad → Bool) : Prop :=
  ∃ q ∈ Q, f q = true ∧ ∀ q' ∈ Q, f q' = true → q' = q

/-- Criterion 3 form: '[N] rdf:type np:Nanopublication [H]' (any [N], any [H]). -/
def formType (q : Quad) : Bool := q.p == .iri rdfType && q.o == .iri npNanopublication

/-- Criteria 4-6 form: '[N] prop [X] [H]' for given [N], [H] (any [X]). -/
def formLink (N H prop : IRI) (q : Quad) : Bool :=
  q.s == .iri N && q.p == .iri prop && q.g == some H

/-- A term mentions `x` in subject, predicate or object position ("reference to", "link to"). -/
def Quad.refersTo (q : Quad) (x : IRI) : Bool :=
  q.s == .iri x || q.p == .iri x || q.o == .iri x

/-- Criterion 1. "A nanopublication consists of a set of RDF quads (i.e.
subject-predicate-object + context)". Holds by the type `QuadSet`; the RDF 1.1 position
restrictions are added here. -/
abbrev Crit1 (Q : QuadSet) : Prop := ∀ q ∈ Q, q.triple.WF

/-- The graph of a quad is given and is a valid URI. -/
def graphValid (validURI : IRI → Bool) (q : Quad) : Bool :=
  match q.g with | some u => validURI u | none => false

/-- Criterion 2. "The context (i.e. graph) of each triple has to be specified as a valid URI (i.e.
no null values)". URI validity (RFC 3986) is the parameter `validURI`. -/
abbrev Crit2 (validURI : IRI → Bool) (Q : QuadSet) : Prop :=
  ∀ q ∈ Q, graphValid validURI q = true

/-- Criterion 3. "There is exactly one quad of the form '[N] rdf:type np:Nanopublication [H]',
which identifies [N] as the nanopublication URI, and [H] as the head URI". -/
abbrev Crit3 (Q : QuadSet) (x : Ids) : Prop :=
  Unique Q formType ∧ ⟨.iri x.N, .iri rdfType, .iri npNanopublication, some x.H⟩ ∈ Q

/-- Criterion 4. "... exactly one quad of the form '[N] np:hasAssertion [A] [H]', which
identifies [A] as the assertion URI". -/
abbrev Crit4 (Q : QuadSet) (x : Ids) : Prop :=
  Unique Q (formLink x.N x.H npHasAssertion) ∧ ⟨.iri x.N, .iri npHasAssertion, .iri x.A, some x.H⟩ ∈ Q

/-- Criterion 5. "... exactly one quad of the form '[N] np:hasProvenance [P] [H]'". -/
abbrev Crit5 (Q : QuadSet) (x : Ids) : Prop :=
  Unique Q (formLink x.N x.H npHasProvenance) ∧ ⟨.iri x.N, .iri npHasProvenance, .iri x.P, some x.H⟩ ∈ Q

/-- Criterion 6. "... exactly one quad of the form '[N] np:hasPublicationInfo [I] [H]'". -/
abbrev Crit6 (Q : QuadSet) (x : Ids) : Prop :=
  Unique Q (formLink x.N x.H npHasPublicationInfo) ∧
    ⟨.iri x.N, .iri npHasPublicationInfo, .iri x.I, some x.H⟩ ∈ Q

/-- Criterion 7. "The URIs for [N], [H], [A], [P], [I] must all be different". -/
abbrev Crit7 (x : Ids) : Prop :=
  x.N ≠ x.H ∧ x.N ≠ x.A ∧ x.N ≠ x.P ∧ x.N ≠ x.I ∧ x.H ≠ x.A ∧ x.H ≠ x.P ∧ x.H ≠ x.I ∧
  x.A ≠ x.P ∧ x.A ≠ x.I ∧ x.P ≠ x.I

/-- Criterion 8. "All triples must be placed in one of [H] or [A] or [P] or [I]". -/
abbrev Crit8 (Q : QuadSet) (x : Ids) : Prop :=
  ∀ q ∈ Q, q.g = some x.H ∨ q.g = some x.A ∨ q.g = some x.P ∨ q.g = some x.I

/-- Criterion 9. "Triples in [P] have at least one reference to [A]" (read collectively: some
triple of [P] refers to [A]; Observation 4). -/
abbrev Crit9 (Q : QuadSet) (x : Ids) : Prop := ∃ q ∈ Q, q.g = some x.P ∧ q.refersTo x.A = true

/-- Criterion 10. "Triples in [I] have at least one reference to [N]" (collective reading). -/
abbrev Crit10 (Q : QuadSet) (x : Ids) : Prop := ∃ q ∈ Q, q.g = some x.I ∧ q.refersTo x.N = true

/-- Criterion 9, per-triple reading (each triple of [P] refers to [A]); kept for comparison. -/
abbrev Crit9Each (Q : QuadSet) (x : Ids) : Prop := ∀ q ∈ Q, q.g = some x.P → q.refersTo x.A = true

/-- Criterion 10, per-triple reading. -/
abbrev Crit10Each (Q : QuadSet) (x : Ids) : Prop := ∀ q ∈ Q, q.g = some x.I → q.refersTo x.N = true

/-- §5: all ten criteria, for given identifiers. -/
abbrev WellFormedWith (validURI : IRI → Bool) (Q : QuadSet) (x : Ids) : Prop :=
  Crit1 Q ∧ Crit2 validURI Q ∧ Crit3 Q x ∧ Crit4 Q x ∧ Crit5 Q x ∧ Crit6 Q x ∧ Crit7 x ∧
  Crit8 Q x ∧ Crit9 Q x ∧ Crit10 Q x

instance instDecWellFormedWith (v : IRI → Bool) (Q : QuadSet) (x : Ids) :
    Decidable (WellFormedWith v Q x) :=
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (Crit1 Q))) <|
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (Crit2 v Q))) <|
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (Crit3 Q x))) <|
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (Crit4 Q x))) <|
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (Crit5 Q x))) <|
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (Crit6 Q x))) <|
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (Crit7 x))) <|
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (Crit8 Q x))) <|
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (Crit9 Q x))) (inferInstanceAs (Decidable (Crit10 Q x)))

/-- §5 "A nanopublication MUST comply with all of the following criteria to be considered
well-formed". -/
def WellFormed (validURI : IRI → Bool) (Q : QuadSet) : Prop := ∃ x, WellFormedWith validURI Q x

/-! ### Decision procedure for §5 -/

/-- The unique quad matching `f`, if there is exactly one. -/
def findUnique (Q : QuadSet) (f : Quad → Bool) : Option Quad :=
  match Q.find? f with
  | none => none
  | some q => if Q.all (fun q' => !f q' || decide (q' = q)) then some q else none

theorem findUnique_eq_some {Q : QuadSet} {f : Quad → Bool} {q : Quad} :
    findUnique Q f = some q ↔ (q ∈ Q ∧ f q = true ∧ ∀ q' ∈ Q, f q' = true → q' = q) := by
  constructor
  · intro h
    unfold findUnique at h
    split at h
    · simp at h
    · rename_i q0 hq0
      by_cases hall : Q.all (fun q' => !f q' || decide (q' = q0)) = true
      · simp only [hall, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_of_find?_eq_some hq0, List.find?_some hq0, ?_⟩
        intro q' hq' hf
        have := List.all_eq_true.mp hall q' hq'
        simp [hf] at this
        exact this
      · simp [hall] at h
  · rintro ⟨hm, hf, hu⟩
    unfold findUnique
    split
    · rename_i hn
      have := List.find?_eq_none.mp hn q hm
      simp [hf] at this
    · rename_i q0 hq0
      have hq0m := List.mem_of_find?_eq_some hq0
      have hq0f := List.find?_some hq0
      have : q0 = q := hu q0 hq0m hq0f
      subst this
      have hall : Q.all (fun q' => !f q' || decide (q' = q0)) = true := by
        apply List.all_eq_true.mpr
        intro q' hq'
        by_cases hf' : f q' = true
        · simp [hu q' hq' hf']
        · simp [hf']
      simp [hall]

/-- Unique matching quad as a `Prop`, in terms of `findUnique`. -/
theorem unique_iff_findUnique {Q : QuadSet} {f : Quad → Bool} :
    Unique Q f ↔ ∃ q, findUnique Q f = some q := by
  constructor
  · rintro ⟨q, hm, hf, hu⟩; exact ⟨q, findUnique_eq_some.mpr ⟨hm, hf, hu⟩⟩
  · rintro ⟨q, h⟩; obtain ⟨hm, hf, hu⟩ := findUnique_eq_some.mp h; exact ⟨q, hm, hf, hu⟩

/-- The object of a criterion 4-6 quad, if it is an IRI. -/
def objIri (q : Quad) : Option IRI := match q.o with | .iri u => some u | _ => none

/-- Compute the identifiers that criteria 3-6 single out, if they exist. -/
def candidateIds (Q : QuadSet) : Option Ids :=
  match findUnique Q formType with
  | none => none
  | some q =>
    match q.s, q.g with
    | .iri N, some H =>
      match (findUnique Q (formLink N H npHasAssertion)).bind objIri,
            (findUnique Q (formLink N H npHasProvenance)).bind objIri,
            (findUnique Q (formLink N H npHasPublicationInfo)).bind objIri with
      | some A, some P, some I => some ⟨N, H, A, P, I⟩
      | _, _, _ => none
    | _, _ => none

private theorem link_obj {Q : QuadSet} {N H prop X : IRI}
    (hu : Unique Q (formLink N H prop)) (hm : (⟨.iri N, .iri prop, .iri X, some H⟩ : Quad) ∈ Q) :
    (findUnique Q (formLink N H prop)).bind objIri = some X := by
  obtain ⟨q, hq, hf, hall⟩ := hu
  have hfx : formLink N H prop ⟨.iri N, .iri prop, .iri X, some H⟩ = true := by simp [formLink]
  have hx := hall _ hm hfx
  have : findUnique Q (formLink N H prop) = some q := findUnique_eq_some.mpr ⟨hq, hf, hall⟩
  rw [this, ← hx]; rfl

/-- The identifiers of a well-formed nanopublication are those that `candidateIds` computes. -/
theorem wellFormedWith_candidate {v : IRI → Bool} {Q : QuadSet} {x : Ids}
    (h : WellFormedWith v Q x) : candidateIds Q = some x := by
  obtain ⟨_, _, ⟨hu3, hm3⟩, ⟨hu4, hm4⟩, ⟨hu5, hm5⟩, ⟨hu6, hm6⟩, _⟩ := h
  obtain ⟨q, hq, hf, hall⟩ := hu3
  have hfx : formType ⟨.iri x.N, .iri rdfType, .iri npNanopublication, some x.H⟩ = true := by
    simp [formType]
  have hx := hall _ hm3 hfx
  have h3 : findUnique Q formType = some q := findUnique_eq_some.mpr ⟨hq, hf, hall⟩
  unfold candidateIds
  rw [h3, ← hx]
  simp only
  rw [link_obj hu4 hm4, link_obj hu5 hm5, link_obj hu6 hm6]

/-- §5 reduces to checking the computed identifiers. -/
theorem wellFormed_iff (v : IRI → Bool) (Q : QuadSet) :
    WellFormed v Q ↔ ∃ x, candidateIds Q = some x ∧ WellFormedWith v Q x := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, wellFormedWith_candidate hx, hx⟩
  · rintro ⟨x, _, hx⟩; exact ⟨x, hx⟩

/-- Executable well-formedness check. -/
def wellFormedB (v : IRI → Bool) (Q : QuadSet) : Bool :=
  match candidateIds Q with
  | none => false
  | some x => decide (WellFormedWith v Q x)

theorem wellFormedB_iff (v : IRI → Bool) (Q : QuadSet) : wellFormedB v Q = true ↔ WellFormed v Q := by
  rw [wellFormed_iff]
  unfold wellFormedB
  split
  · rename_i h; simp [h]
  · rename_i x h; simp [h]

instance (v : IRI → Bool) (Q : QuadSet) : Decidable (WellFormed v Q) :=
  decidable_of_iff _ (wellFormedB_iff v Q)

/-! ## §1 and §3: the parts of a nanopublication -/

/-- §1 "A nanopublication consists of an assertion, the provenance of the assertion (simply called
"provenance"), and the provenance of the whole nanopublication (called "publication info")";
§3 "Each of the three parts ... is represented as an RDF graph", and "The nanopublication itself
has its own identifier ... and is linked to its parts via triples in an additional head graph".
`head` holds head triples beyond the four required ones. -/
structure Nanopublication where
  ids : Ids
  assertion : Graph
  provenance : Graph
  pubinfo : Graph
  extraHead : Graph := []
  deriving Repr

/-- §3, the head graph: "`: a np:Nanopublication . : np:hasAssertion :assertion .
: np:hasProvenance :provenance . : np:hasPublicationInfo :pubinfo .`" -/
def Nanopublication.head (n : Nanopublication) : Graph :=
  [ ⟨.iri n.ids.N, .iri rdfType, .iri npNanopublication⟩,
    ⟨.iri n.ids.N, .iri npHasAssertion, .iri n.ids.A⟩,
    ⟨.iri n.ids.N, .iri npHasProvenance, .iri n.ids.P⟩,
    ⟨.iri n.ids.N, .iri npHasPublicationInfo, .iri n.ids.I⟩ ] ++ n.extraHead

/-- The quads of a nanopublication: each part in its own named graph. -/
def Nanopublication.toQuads (n : Nanopublication) : QuadSet :=
  inGraph n.ids.H n.head ++ inGraph n.ids.A n.assertion ++ inGraph n.ids.P n.provenance ++
    inGraph n.ids.I n.pubinfo

/-- Read the parts back from a quad set, given its identifiers. -/
def Nanopublication.ofQuads (Q : QuadSet) (x : Ids) : Nanopublication :=
  { ids := x, assertion := graphOf Q x.A, provenance := graphOf Q x.P, pubinfo := graphOf Q x.I,
    extraHead := (graphOf Q x.H).filter fun t =>
      !(t == ⟨.iri x.N, .iri rdfType, .iri npNanopublication⟩ ||
        t == ⟨.iri x.N, .iri npHasAssertion, .iri x.A⟩ ||
        t == ⟨.iri x.N, .iri npHasProvenance, .iri x.P⟩ ||
        t == ⟨.iri x.N, .iri npHasPublicationInfo, .iri x.I⟩) }

/-- §3 "The provenance graph of the nanopublication contains one or more RDF triples". -/
abbrev ProvenanceNonEmpty (Q : QuadSet) (x : Ids) : Prop := ∃ q ∈ Q, q.g = some x.P

/-- §3 "The provenance graph of a nanopublication MUST contain a link to the assertion graph
identifier." (Same content as criterion 9.) -/
abbrev ProvenanceLinksAssertion (Q : QuadSet) (x : Ids) : Prop := Crit9 Q x

/-- §3 "The publication information graph contains one or more RDF triples". -/
abbrev PubinfoNonEmpty (Q : QuadSet) (x : Ids) : Prop := ∃ q ∈ Q, q.g = some x.I

/-- §3 "the subject of the triples in the publicationInfo graph MUST be the nanopublication
URI". -/
abbrev PubinfoSubjects (Q : QuadSet) (x : Ids) : Prop := ∀ q ∈ Q, q.g = some x.I → q.s = .iri x.N

/-- Which predicates count as "attribution" and as "timestamp" (§3 SHOULD); the document names
none in general, so they are a parameter. `defaultVocab` uses those of the document's example
(`dct:creator`, `dct:created`) and their usual PROV/PAV counterparts. -/
structure PubinfoVocab where
  attribution : List IRI
  timestamp : List IRI

def defaultVocab : PubinfoVocab :=
  { attribution := [dctNS ++ npcs% "creator", provNS ++ npcs% "wasAttributedTo",
                    pavNS ++ npcs% "createdBy", pavNS ++ npcs% "authoredBy"],
    timestamp := [dctNS ++ npcs% "created", provNS ++ npcs% "generatedAtTime"] }

/-- §3 "[the publicationInfo graph] SHOULD contain attribution and timestamp". -/
abbrev PubinfoAttributionTimestamp (voc : PubinfoVocab) (Q : QuadSet) (x : Ids) : Prop :=
  (∃ q ∈ Q, q.g = some x.I ∧ ∃ p ∈ voc.attribution, q.p = .iri p) ∧
  (∃ q ∈ Q, q.g = some x.I ∧ ∃ p ∈ voc.timestamp, q.p = .iri p)

/-- §3, all requirements stated with MUST or as plain facts. -/
abbrev BasicElementsMust (Q : QuadSet) (x : Ids) : Prop :=
  ProvenanceNonEmpty Q x ∧ ProvenanceLinksAssertion Q x ∧ PubinfoNonEmpty Q x ∧ PubinfoSubjects Q x

/-- §3, the SHOULD statement. -/
abbrev BasicElementsShould (voc : PubinfoVocab) (Q : QuadSet) (x : Ids) : Prop :=
  PubinfoAttributionTimestamp voc Q x

/-- §3 implies criteria 9 and 10 (given a non-empty publication information graph). -/
theorem basic_implies_crit9_crit10 {Q : QuadSet} {x : Ids} (h : BasicElementsMust Q x) :
    Crit9 Q x ∧ Crit10 Q x := by
  obtain ⟨_, h9, ⟨q, hq, hg⟩, hs⟩ := h
  exact ⟨h9, q, hq, hg, by simp [Quad.refersTo, hs q hq hg]⟩

/-! ## §4 and §5 together: what the ontology entails about a well-formed head -/

private theorem sat_mem {I : Interp} {G : Graph} (h : I.satGraph G) {s o : Term} {p : IRI}
    (hm : (⟨s, .iri p, o⟩ : Triple) ∈ G) : I.pext p s o := (h _ hm).1

private theorem head_mem {Q : QuadSet} {x : Ids} {p o : Term}
    (hm : (⟨.iri x.N, p, o, some x.H⟩ : Quad) ∈ Q) : (⟨.iri x.N, p, o⟩ : Triple) ∈ graphOf Q x.H := by
  unfold graphOf
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hm, by simp⟩, rfl⟩

/-- Ontology look-up used in the proofs below. -/
private theorem ax {I : Interp} (h : I.satOntology) (a : OntTriple) (hm : a ∈ npOntology) :
    I.satAxiom a := h a hm

/-- In every model of the ontology and of the head graph of a well-formed nanopublication,
[N] is a `np:Nanopublication`, [A] a `np:Assertion`, [P] a `np:Provenance`, [I] a
`np:PublicationInfo`, and all three are `rdfg:Graph`s. -/
theorem wf_head_entails {v : IRI → Bool} {Q : QuadSet} {x : Ids} (h : WellFormedWith v Q x) :
    EntailsType (graphOf Q x.H) (.iri x.N) npNanopublication ∧
    EntailsType (graphOf Q x.H) (.iri x.A) npAssertion ∧
    EntailsType (graphOf Q x.H) (.iri x.P) npProvenance ∧
    EntailsType (graphOf Q x.H) (.iri x.I) npPublicationInfo ∧
    EntailsType (graphOf Q x.H) (.iri x.A) rdfgGraph ∧
    EntailsType (graphOf Q x.H) (.iri x.P) rdfgGraph ∧
    EntailsType (graphOf Q x.H) (.iri x.I) rdfgGraph := by
  obtain ⟨_, _, ⟨_, hm3⟩, ⟨_, hm4⟩, ⟨_, hm5⟩, ⟨_, hm6⟩, _⟩ := h
  have rA : ∀ I : Interp, I.satOntology → I.satGraph (graphOf Q x.H) → I.cext npAssertion (.iri x.A) :=
    fun I ho hg => by
      have := ax ho ⟨npHasAssertion, rdfsRange, npAssertion⟩ (by decide)
      simp [Interp.satAxiom, show rdfsRange ≠ rdfType by decide,
        show rdfsRange ≠ rdfsSubClassOf by decide, show rdfsRange ≠ rdfsDomain by decide] at this
      exact this _ _ (sat_mem hg (head_mem hm4))
  have rP : ∀ I : Interp, I.satOntology → I.satGraph (graphOf Q x.H) → I.cext npProvenance (.iri x.P) :=
    fun I ho hg => by
      have := ax ho ⟨npHasProvenance, rdfsRange, npProvenance⟩ (by decide)
      simp [Interp.satAxiom, show rdfsRange ≠ rdfType by decide,
        show rdfsRange ≠ rdfsSubClassOf by decide, show rdfsRange ≠ rdfsDomain by decide] at this
      exact this _ _ (sat_mem hg (head_mem hm5))
  have rI : ∀ I : Interp, I.satOntology → I.satGraph (graphOf Q x.H) →
      I.cext npPublicationInfo (.iri x.I) :=
    fun I ho hg => by
      have := ax ho ⟨npHasPublicationInfo, rdfsRange, npPublicationInfo⟩ (by decide)
      simp [Interp.satAxiom, show rdfsRange ≠ rdfType by decide,
        show rdfsRange ≠ rdfsSubClassOf by decide, show rdfsRange ≠ rdfsDomain by decide] at this
      exact this _ _ (sat_mem hg (head_mem hm6))
  have sub : ∀ (I : Interp) (c : IRI), I.satOntology →
      (⟨c, rdfsSubClassOf, rdfgGraph⟩ : OntTriple) ∈ npOntology → ∀ t, I.cext c t → I.cext rdfgGraph t :=
    fun I c ho hm => by
      have := ax ho _ hm
      simpa [Interp.satAxiom, show rdfsSubClassOf ≠ rdfType by decide] using this
  refine ⟨?_, rA, rP, rI, ?_, ?_, ?_⟩
  · intro I _ hg
    have := (hg _ (head_mem hm3)).2 rfl npNanopublication rfl
    exact this
  · intro I ho hg; exact sub I _ ho (by decide) _ (rA I ho hg)
  · intro I ho hg; exact sub I _ ho (by decide) _ (rP I ho hg)
  · intro I ho hg; exact sub I _ ho (by decide) _ (rI I ho hg)

/-- §4 declares the three link properties functional; in a well-formed nanopublication the head
graph indeed has exactly one value for each of them on [N] (criteria 4-6). -/
theorem wf_head_functional {v : IRI → Bool} {Q : QuadSet} {x : Ids} (h : WellFormedWith v Q x)
    (o : Term) (hm : (⟨.iri x.N, .iri npHasAssertion, o, some x.H⟩ : Quad) ∈ Q) : o = .iri x.A := by
  obtain ⟨_, _, _, ⟨⟨q, _, _, hall⟩, hm4⟩, _⟩ := h
  have e1 := hall _ hm (by simp [formLink])
  have e2 := hall _ hm4 (by simp [formLink])
  rw [← e2] at e1
  exact (Quad.mk.inj e1).2.2.1

/-! ## §6 Query Template -/

/-- First branch of the query: `graph ?G {: a np:Nanopublication}`. -/
def branch1 (Q : QuadSet) (N G : IRI) : Prop :=
  (⟨.iri N, .iri rdfType, .iri npNanopublication, some G⟩ : Quad) ∈ Q

/-- Second branch: `graph ?H {: a np:Nanopublication {: np:hasAssertion ?G} union
{: np:hasProvenance ?G} union {: np:hasPublicationInfo ?G}}`. -/
def branch2 (Q : QuadSet) (N G : IRI) : Prop :=
  ∃ H, (⟨.iri N, .iri rdfType, .iri npNanopublication, some H⟩ : Quad) ∈ Q ∧
    ∃ prop ∈ [npHasAssertion, npHasProvenance, npHasPublicationInfo],
      (⟨.iri N, .iri prop, .iri G, some H⟩ : Quad) ∈ Q

/-- A solution `(?G, ?S, ?P, ?O)` of the query template for nanopublication URI `N` (the `:` of
the template), with `graph ?G {?S ?P ?O}` joined to the union of the two branches. -/
def QueryResult (Q : QuadSet) (N G : IRI) (S P O : Term) : Prop :=
  (branch1 Q N G ∨ branch2 Q N G) ∧ (⟨S, P, O, some G⟩ : Quad) ∈ Q

def branch1B (Q : QuadSet) (N G : IRI) : Bool :=
  decide ((⟨.iri N, .iri rdfType, .iri npNanopublication, some G⟩ : Quad) ∈ Q)

def branch2B (Q : QuadSet) (N G : IRI) : Bool :=
  Q.any fun q => q.s == .iri N && q.p == .iri rdfType && q.o == .iri npNanopublication &&
    match q.g with
    | some H => [npHasAssertion, npHasProvenance, npHasPublicationInfo].any fun prop =>
        decide ((⟨.iri N, .iri prop, .iri G, some H⟩ : Quad) ∈ Q)
    | none => false

/-- The quads returned by the query (as a set; SPARQL's multiset of solutions is not kept). -/
def queryTemplate (Q : QuadSet) (N : IRI) : QuadSet :=
  Q.filter fun q => match q.g with
    | some G => branch1B Q N G || branch2B Q N G
    | none => false

theorem branch2B_iff (Q : QuadSet) (N G : IRI) : branch2B Q N G = true ↔ branch2 Q N G := by
  unfold branch2B branch2
  constructor
  · intro h
    obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp h
    obtain ⟨s, p, o, g⟩ := q
    cases g with
    | none => simp at hc
    | some H =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨hs, hp⟩, ho⟩, hr⟩ := hc
      subst hs hp ho
      obtain ⟨prop, hprop, hd⟩ := List.any_eq_true.mp hr
      exact ⟨H, hq, prop, hprop, of_decide_eq_true hd⟩
  · rintro ⟨H, hH, prop, hprop, hm⟩
    apply List.any_eq_true.mpr
    refine ⟨_, hH, ?_⟩
    simp only [beq_self_eq_true, Bool.and_self, Bool.true_and]
    exact List.any_eq_true.mpr ⟨prop, hprop, decide_eq_true hm⟩

theorem queryTemplate_spec (Q : QuadSet) (N : IRI) (q : Quad) :
    q ∈ queryTemplate Q N ↔ ∃ G, q.g = some G ∧ QueryResult Q N G q.s q.p q.o := by
  unfold queryTemplate QueryResult
  rw [List.mem_filter]
  obtain ⟨s, p, o, g⟩ := q
  cases g with
  | none => simp
  | some G =>
    simp only [Option.some.injEq, exists_eq_left', Bool.or_eq_true, ← branch2B_iff, branch1B,
      decide_eq_true_eq, branch1]
    constructor
    · rintro ⟨hm, hb⟩; exact ⟨hb, hm⟩
    · rintro ⟨hb, hm⟩; exact ⟨hm, hb⟩

/-- §6 "To extract an entire nanopublication from a triple store, the following SPARQL query
template can be used": on a well-formed nanopublication, the query returns every quad. -/
theorem query_extracts_all {v : IRI → Bool} {Q : QuadSet} {x : Ids} (h : WellFormedWith v Q x)
    (q : Quad) (hq : q ∈ Q) : q ∈ queryTemplate Q x.N := by
  obtain ⟨_, _, ⟨_, hm3⟩, ⟨_, hm4⟩, ⟨_, hm5⟩, ⟨_, hm6⟩, _, h8, _⟩ := h
  rw [queryTemplate_spec]
  rcases h8 q hq with hg | hg | hg | hg
  · exact ⟨_, hg, Or.inl (by rw [branch1]; exact hm3), by rw [← hg]; exact hq⟩
  · exact ⟨_, hg, Or.inr ⟨_, hm3, _, by simp, hm4⟩, by rw [← hg]; exact hq⟩
  · exact ⟨_, hg, Or.inr ⟨_, hm3, _, by simp, hm5⟩, by rw [← hg]; exact hq⟩
  · exact ⟨_, hg, Or.inr ⟨_, hm3, _, by simp, hm6⟩, by rw [← hg]; exact hq⟩

/-- The query returns only quads of the store. -/
theorem queryTemplate_sub (Q : QuadSet) (N : IRI) (q : Quad) (h : q ∈ queryTemplate Q N) : q ∈ Q :=
  (List.mem_filter.mp h).1

end Owl2Verify.SemWeb.Full.Nanopub
