import Owl2Verify.SemWeb.Full.ActivityStreams.Vocab
/-!
# Activity Streams 2.0: obligations on implementations

Core Section 6 (documenting what an implementation does with personal information), Core 8.1
errata (fragment identifiers), Vocab Section 1 (support for the Extended properties) and Vocab
5.3 (support for the Place properties). An implementation is modelled by what the clauses talk
about: the terms it can serialize and deserialize, the types it supports, and what it has
documented.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- What an implementation can do, as far as Vocab 1 and 5.3 talk about it. -/
structure Implementation where
  /-- the terms it can serialize in the Core syntax -/
  serializes : Term → Bool
  /-- the terms it can deserialize from the Core syntax -/
  deserializes : Term → Bool
  /-- the types it supports (for a consumer: the types it processes) -/
  supportsType : Cls → Bool
  /-- the terms whose use it supports -/
  supportsTerm : Term → Bool

/-- Vocab 1: "a Core set of properties describing the generalized structure of an Activity; and
an Extended set of properties that cover specific types of Activities and Artifacts". Read
through the Core types of Core 4: the Core properties are those of the Core types, the Extended
properties the other properties of Section 4. -/
def coreProps : List Term := coreTypes.flatMap listedProps

/-- The Extended properties. -/
def extendedProps : List Term := allTerms.filter (fun t => !coreProps.contains t)

/-- Vocab 1: "all implementations MUST at least be capable of serializing and deserializing the
Extended properties in accordance with the Activity Streams 2.0 Core Syntax". -/
def CapableOfExtended (i : Implementation) : Prop :=
  ∀ t ∈ extendedProps, i.serializes t = true ∧ i.deserializes t = true

/-- Vocab 5.3 (the section names these properties): longitude and latitude, the `radius`, the
`altitude` and the `accuracy` of a Place. -/
def placeProps : List Term := [.longitude, .latitude, .radius, .altitude, .accuracy]

/-- Vocab 5.3: "consuming implementations that support the Place object MUST support the use of
these properties". -/
def SupportsPlaceProps (i : Implementation) : Prop :=
  i.supportsType .Place = true → ∀ t ∈ placeProps, i.supportsTerm t = true

/-- An implementation that does everything. -/
def fullImpl : Implementation := ⟨fun _ => true, fun _ => true, fun _ => true, fun _ => true⟩

theorem fullImpl_extended : CapableOfExtended fullImpl := fun _ _ => ⟨rfl, rfl⟩
theorem fullImpl_place : SupportsPlaceProps fullImpl := fun _ _ _ => rfl

/-- The Extended properties are not empty and the Core ones are not among them. -/
theorem extended_props_checks :
    extendedProps.length + (allTerms.filter (fun t => coreProps.contains t)).length = 62 ∧
    0 < extendedProps.length ∧ extendedProps.contains .actor = false ∧
    extendedProps.contains .accuracy = true := by decide +kernel

/-- An implementation without Place support for `radius` violates Vocab 5.3 (and one that
cannot serialize `accuracy` violates Vocab 1). -/
theorem place_violation :
    ¬ SupportsPlaceProps ⟨fun _ => true, fun _ => true, fun _ => true, fun t => !(t == .radius)⟩ := by
  intro h
  have := h rfl .radius (by decide +kernel)
  simp at this

theorem extended_violation :
    ¬ CapableOfExtended ⟨fun t => !(t == .accuracy), fun _ => true, fun _ => true, fun _ => true⟩ := by
  intro h
  have := (h .accuracy (by decide +kernel)).1
  simp at this

/-! ## Core 6: documentation of the handling of personal information -/

/-- The five things Core 6 requires an implementation to "openly and publicly document and
communicate to all potential users". -/
structure PrivacyDocumentation where
  /-- (a) the kinds of potentially sensitive personal information published, consumed or
  collected -/
  kinds : Bool
  /-- (b) the reasons for publishing, consuming and collecting it -/
  reasons : Bool
  /-- (c) the manner in which it is used -/
  usage : Bool
  /-- (d) the identity of any other party with whom it is shared -/
  parties : Bool
  /-- (e) the reason it is shared with other parties -/
  sharingReasons : Bool
  /-- the documentation is open and public and is communicated to all potential users -/
  publicAndCommunicated : Bool

/-- Core 6: "Implementations that produce or consume Activity Streams 2.0 documents MUST take
steps to openly and publicly document and communicate to all potential users: (a) ... (e)". -/
def PrivacyDocumented (d : PrivacyDocumentation) : Prop :=
  d.kinds = true ∧ d.reasons = true ∧ d.usage = true ∧ d.parties = true ∧
    d.sharingReasons = true ∧ d.publicAndCommunicated = true

theorem privacy_complete : PrivacyDocumented ⟨true, true, true, true, true, true⟩ := by
  simp [PrivacyDocumented]

theorem privacy_missing_e : ¬ PrivacyDocumented ⟨true, true, true, true, false, true⟩ := by
  simp [PrivacyDocumented]

/-! ## Core 8.1 (errata): fragment identifiers -/

/-- The treatment of a fragment identifier by RDF 1.1 Concepts, the argument that stands for
that document: the resource a fragment of a document IRI identifies. -/
abbrev FragmentTreatment := String → String → Option String

/-- Core 8.1, errata: "Fragment identifiers used with application/activity+json are treated as
in RDF syntaxes, as per RDF 1.1 Concepts and Abstract Syntax": the treatment `treat` used for
the media type is the one of the RDF syntaxes (`rdfConcepts`). -/
def FragmentsAsInRdf (treat rdfConcepts : FragmentTreatment) : Prop :=
  ∀ doc frag, treat doc frag = rdfConcepts doc frag

theorem fragments_refl (r : FragmentTreatment) : FragmentsAsInRdf r r := fun _ _ => rfl

end Owl2Verify.SemWeb.Full.ActivityStreams
