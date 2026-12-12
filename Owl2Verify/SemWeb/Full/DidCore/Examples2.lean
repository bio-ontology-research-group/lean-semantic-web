import Owl2Verify.SemWeb.Full.DidCore.Examples
/-!
# DID Core v1.0: the document's examples, Section 7, and an example registry

A two-version registry for `did:example:123456789abcdefghi` (Example 15's document, then the
same document with a service added) and a deactivated DID; checks of `resolve`,
`resolveRepresentation`, `dereference` and of Examples 24 to 29 (metadata structures).
-/

namespace Owl2Verify.SemWeb.Full.DidCore.Examples

open Owl2Verify.SemWeb.Full.DidCore

def did1 : String := "did:example:123456789abcdefghi"

def v1Doc : Value := ex15Model "authentication"

def v2Doc : Value := v1Doc.insert "service" (.set [
  .map [("id", s "did:example:123456789abcdefghi#files"), ("type", s "FileStorage"),
        ("serviceEndpoint", s "https://example.com/")],
  .map [("id", s "#agent"), ("type", s "Agent"), ("serviceEndpoint", s "https://agent.example.com/")]])

def did2 : String := "did:example:gone"

def exVdr : Vdr where
  lookup := fun d =>
    if d = did1 then some {
      versions := [{ versionId := "1", time := "2019-03-23T06:35:22Z", doc := v1Doc,
                     rse := [("@context", ctxEd2020)] },
                   { versionId := "2", time := "2023-08-10T13:40:06Z", doc := v2Doc,
                     rse := [("@context", ctxEd2020)] }] }
    else if d = did2 then some {
      versions := [{ versionId := "1", time := "2020-12-20T19:17:47Z", doc := .map [("id", s did2)] }],
      deactivated := true }
    else none

/-- The example registry is well formed (checked on its two DIDs; every other DID is
absent). -/
theorem exVdr_entries :
    checkDocument {} v1Doc = [] ∧ checkDocument {} v2Doc = [] ∧
    checkDocument {} (.map [("id", s did2)]) = [] ∧
    docId v1Doc = did1 ∧ docId v2Doc = did1 := by decide +kernel

/-! ## 7.1 `resolve` -/

def rLatest := refResolve exVdr did1 []
def rV1 := refResolve exVdr did1 [("versionId", s "1")]

/-- 7.1.3: the latest version has `created`, `updated`, `versionId`, no `nextUpdate`. -/
theorem resolve_latest :
    rLatest.didResolutionMetadata.error = none ∧
    (rLatest.didDocument.map (fun d => d.beq v2Doc)) = some true ∧
    rLatest.didDocumentMetadata.created = some "2019-03-23T06:35:22Z" ∧
    rLatest.didDocumentMetadata.updated = some "2023-08-10T13:40:06Z" ∧
    rLatest.didDocumentMetadata.versionId = some "2" ∧
    rLatest.didDocumentMetadata.nextUpdate = none ∧
    rLatest.didDocumentMetadata.deactivated = none := by decide +kernel

/-- 7.1.3: an older version has no `updated` ("omitted if an Update operation has never
been performed" up to that version) and has `nextUpdate` / `nextVersionId`. -/
theorem resolve_version1 :
    (rV1.didDocument.map (fun d => d.beq v1Doc)) = some true ∧
    rV1.didDocumentMetadata.updated = none ∧
    rV1.didDocumentMetadata.nextUpdate = some "2023-08-10T13:40:06Z" ∧
    rV1.didDocumentMetadata.nextVersionId = some "2" := by decide +kernel

/-- `versionTime` selects the version valid at that time. -/
theorem resolve_versionTime :
    ((refResolve exVdr did1 [("versionTime", s "2020-01-01T00:00:00Z")]).didDocumentMetadata.versionId) =
      some "1" := by decide +kernel

/-- 7.1.3 `deactivated`: "If a DID has been deactivated, DID document metadata MUST include
this property with the boolean value true." -/
theorem resolve_deactivated :
    (refResolve exVdr did2 []).didDocumentMetadata.deactivated = some true := by decide +kernel

/-- 7.1.2 errors, and Examples 26/27: "notFound"; `invalidDid` for a syntactically invalid
DID. -/
theorem resolve_errors :
    (refResolve exVdr "did:example:nothere" []).didResolutionMetadata.error = some "notFound" ∧
    (Value.map (refResolve exVdr "did:example:nothere" []).didResolutionMetadata.toMetadata).beq
      (.map [("error", s "notFound")]) = true ∧
    (refResolve exVdr "did:Example:1" []).didResolutionMetadata.error = some "invalidDid" ∧
    (refResolve exVdr "did:example:nothere" []).didDocument.isNone = true := by decide +kernel

/-- Examples 28/29: the document metadata of the latest version as a metadata structure
(7.3) has exactly the `created` / `updated` entries of the example, plus `versionId`. -/
theorem ex28_ex29 :
    (Value.map rLatest.didDocumentMetadata.toMetadata).beq (.map [
      ("created", s "2019-03-23T06:35:22Z"), ("updated", s "2023-08-10T13:40:06Z"),
      ("versionId", s "2")]) = true ∧
    metadataOk rLatest.didDocumentMetadata.toMetadata = true ∧
    docMetaOk did1 rLatest.didDocumentMetadata = true := by decide +kernel

/-- Examples 24/25: `accept` as resolution input metadata is a metadata structure; it may
not be passed to `resolve` (7.1.1). -/
theorem ex24_ex25 :
    metadataOk [("accept", s "application/did+ld+json")] = true ∧
    reprOptionsOk [("accept", s "application/did+ld+json")] = true ∧
    resolveOptionsOk [("accept", s "application/did+ld+json")] = false := by decide +kernel

/-- 7.3: a datetime or integer value is not allowed in a metadata structure. -/
theorem metadata_types : metadataOk [("n", .integer 1)] = false := by decide +kernel

/-! ## 7.1 `resolveRepresentation` -/

/-- `accept` selects the representation and `contentType` is present. -/
theorem resolveRepr_json :
    (refResolveRepr {} exVdr did1 [("accept", s "application/did+json")]).didResolutionMetadata.contentType =
      some "application/did+json" ∧
    (refResolveRepr {} exVdr did1 [("accept", s "application/did+json")]).didResolutionMetadata.error = none := by
  decide +kernel

/-- A one-entry registry, small enough to check the byte stream itself: the JSON
representation (6.2.1) of the document `{"id": "did:example:1"}`. -/
def tinyVdr : Vdr where
  lookup := fun d => if d = "did:example:1" then
    some { versions := [{ versionId := "1", time := "2020-12-20T19:17:47Z", doc := .map [("id", s "did:example:1")] }] }
    else none

theorem resolveRepr_stream :
    (refResolveRepr {} tinyVdr "did:example:1" [("accept", s "application/did+json")]).didDocumentStream =
      "{\"id\":\"did:example:1\"}" := by decide +kernel

/-- Without `accept`: JSON-LD, with the stored `@context`. -/
theorem resolveRepr_default :
    (refResolveRepr {} exVdr did1 []).didResolutionMetadata.contentType = some "application/did+ld+json" := by
  decide +kernel

/-- 7.1.2 `representationNotSupported`. -/
theorem resolveRepr_unsupported :
    (refResolveRepr {} exVdr did1 [("accept", s "application/did+cbor")]).didResolutionMetadata.error =
      some "representationNotSupported" ∧
    (refResolveRepr {} exVdr did1 [("accept", s "application/did+cbor")]).didDocumentStream = "" := by
  decide +kernel

/-! ## 7.2 `dereference` -/

def noPath : DidUrlParts → Value → Option Content := fun _ _ => none

def deref := refDeref {} (refResolve exVdr) noPath

/-- A DID URL without path, query and fragment dereferences to the DID document, with its
document metadata as content metadata. -/
theorem deref_document :
    (match (deref did1 []).contentStream with
     | some (.document d) => d.beq v2Doc
     | _ => false) = true ∧
    (deref did1 []).contentMetadata.length = 3 := by decide +kernel

/-- Example 4 style: a fragment dereferences to the verification method with that id. -/
theorem deref_fragment :
    (match (deref "did:example:123456789abcdefghi#keys-2" []).contentStream with
     | some (.resource m) => m.get? "id" == some (s "did:example:123456789abcdefghi#keys-2")
     | _ => false) = true := by decide +kernel

/-- Example 5 style: a fragment naming a service (given in the document as the relative
`#agent`). -/
theorem deref_service_fragment :
    (match (deref "did:example:123456789abcdefghi#agent" []).contentStream with
     | some (.resource m) => m.get? "type" == some (s "Agent")
     | _ => false) = true := by decide +kernel

/-- Example 8: `service=files&relativeRef=/resume.pdf` selects the service endpoint and
resolves the relative reference against it. -/
theorem ex8_deref :
    (match (deref "did:example:123456789abcdefghi?service=files&relativeRef=/resume.pdf" []).contentStream with
     | some (.url u) => u == "https://example.com/resume.pdf"
     | _ => false) = true := by decide +kernel

/-- Example 6: `service=agent&relativeRef=/credentials#degree`; the fragment of the DID URL
is carried to the result (modelling choice). -/
theorem ex6_deref :
    (match (deref "did:example:123456789abcdefghi?service=agent&relativeRef=/credentials#degree" []).contentStream with
     | some (.url u) => u == "https://agent.example.com/credentials#degree"
     | _ => false) = true := by decide +kernel

/-- Example 3: `versionId=1` dereferences to the first version. -/
theorem ex3_deref :
    (match (deref "did:example:123456789abcdefghi?versionId=1" []).contentStream with
     | some (.document d) => d.beq v1Doc
     | _ => false) = true := by decide +kernel

/-- 7.2.2 errors: `invalidDidUrl` and `notFound`, with empty content and content metadata. -/
theorem deref_errors :
    (deref "did:example:123456789abcdefghi#nokey" []).dereferencingMetadata.error = some "notFound" ∧
    (deref "did:example:123456789abcdefghi#nokey" []).contentStream.isNone = true ∧
    (deref "did:example:1 2" []).dereferencingMetadata.error = some "invalidDidUrl" ∧
    (deref "did:example:123456789abcdefghi/some/path" []).dereferencingMetadata.error = some "notFound" ∧
    (deref "did:example:123?versionTime=yesterday" []).dereferencingMetadata.error = some "invalidDidUrl" := by
  decide +kernel

/-! ## 1.4 / 7: a conforming resolver -/

theorem exVdr_wf : VdrWf {} exVdr := by
  intro d st h
  unfold exVdr at h
  simp only at h
  split at h
  · injection h with h; subst h
    rename_i hd; subst hd
    refine ⟨by simp, ?_, rfl, rfl⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · split at h
    · injection h with h; subst h
      rename_i _ hd; subst hd
      refine ⟨by simp, ?_, rfl, rfl⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · cases h

/-- The reference resolver over the example registry is a conforming DID resolver
(1.4, 7, 7.1). -/
theorem exResolver_conforming :
    ConformingResolver {} (refResolve exVdr) (refResolveRepr {} exVdr) :=
  { resolve_ok := refResolve_contract {} exVdr exVdr_wf
    resolveRepr_ok := refResolveRepr_contract {} exVdr exVdr_wf
    someRepresentation := ⟨did1, [], by decide +kernel⟩ }

/-- The reference dereferencer over it is a conforming DID URL dereferencer (1.4, 7.2). -/
theorem exDereferencer_conforming : ConformingDereferencer deref :=
  refDeref_refResolve_conforming {} exVdr exVdr_wf noPath

end Owl2Verify.SemWeb.Full.DidCore.Examples
