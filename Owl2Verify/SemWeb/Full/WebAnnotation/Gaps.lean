import Owl2Verify.SemWeb.Full.WebAnnotation.Completion
/-!
# Gap pass: extension contexts made available, servers preserving extensions, external resources

* Vocabulary 4: "a JSON-LD context document SHOULD be made available when the term is not from an
  ontology that is already in the Web Annotation context" and "servers SHOULD preserve [unfamiliar
  properties] if they are part of a valid and included context".  Retrieving a context document is
  delegated to HTTP and JSON-LD: `ContextRepo.fetch` is an argument.
* Model 1.4 / 3.2.1: when information from an external resource contradicts what the annotation says
  about it, the external resource is authoritative (`authoritative`).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation
open Json

/-- Retrieval of a JSON-LD context document by its IRI (HTTP and JSON-LD, other specifications):
the term definitions it contains, or `none` when it is not available or not a valid context. -/
structure ContextRepo where
  fetch : String → Option (List CtxEntry)

/-- The context IRIs written in an object's `@context` (a string or an array of strings). -/
def contextIris (o : Json) : List String := o.strs "@context"

/-- All context IRIs anywhere in the document. -/
def allContextIris (j : Json) : List String := (allObjs 12 j).flatMap contextIris

/-- `k` is defined by a valid context that the document includes. -/
def definedByIncluded (R : ContextRepo) (j : Json) (k : String) : Prop :=
  ∃ iri ∈ allContextIris j, ∃ es, R.fetch iri = some es ∧ ∃ e ∈ es, e.term = k

/-- Vocabulary 4: a context document SHOULD be made available for every term that is not in the
Web Annotation context: each unfamiliar key of each object is defined by a context the document
includes, that is available. -/
def ContextsAvailable (R : ContextRepo) (j : Json) : Prop :=
  ∀ o ∈ allObjs 12 j, ∀ k ∈ droppedKeys o, definedByIncluded R j k

/-- Vocabulary 4: "servers SHOULD preserve them if they are part of a valid and included context":
a server is a function from the received document to the document it serves back; each value of
each unfamiliar key that is defined by an included context is still present, under the same key
of some object, in what it serves. -/
def PreservesExtensions (R : ContextRepo) (S : Json → Json) (j : Json) : Prop :=
  ∀ o ∈ allObjs 12 j, ∀ k ∈ droppedKeys o, definedByIncluded R j k →
    ∀ v ∈ o.vals k, ∃ o' ∈ allObjs 12 (S j), v ∈ o'.vals k

/-- The identity server preserves every extension. -/
theorem id_preserves (R : ContextRepo) (j : Json) : PreservesExtensions R id j := by
  intro o ho k hk _ v hv
  exact ⟨o, ho, hv⟩

/-- A server that drops everything preserves nothing, so the predicate is not trivial. -/
theorem drop_not_preserves :
    ¬ PreservesExtensions ⟨fun _ => some [⟨"height", "exif:height", .none, false⟩]⟩ (fun _ => .null)
      (.obj [("@context", .str "http://example.org/ext.jsonld"), ("height", .num 768)]) := by
  intro h
  have := h (.obj [("@context", .str "http://example.org/ext.jsonld"), ("height", .num 768)])
    (by simp [allObjs, allObjs]) "height" (by decide)
    ⟨"http://example.org/ext.jsonld", by decide, _, rfl, ⟨"height", "exif:height", .none, false⟩, by simp, rfl⟩
    (.num 768) (by simp [Json.vals, flat])
  obtain ⟨o', ho', _⟩ := this
  simp [allObjs] at ho'

/-- Model 3.2.1: "if the information provided by the external resource contradicts the information
provided by the annotation about it, then the external resource is authoritative and the
information from the annotation should be disregarded": the information in force is the
resource's own, completed by the annotation's information on keys the resource does not give. -/
def authoritative (fromAnnotation fromResource : List (String × Json)) : List (String × Json) :=
  fromResource ++ fromAnnotation.filter (fun p => !(fromResource.any (fun q => q.1 == p.1)))

theorem authoritative_resource (a r : List (String × Json)) : ∀ p ∈ r, p ∈ authoritative a r := by
  intro p hp; simp [authoritative, hp]

theorem authoritative_disregards (a r : List (String × Json)) (k : String) (v : Json)
    (hk : r.any (fun q => q.1 == k) = true) (h : (k, v) ∈ authoritative a r) : (k, v) ∈ r := by
  simp only [authoritative, List.mem_append, List.mem_filter] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · simp only [List.any_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨k', x⟩, hx, hkk⟩ := hk
    simp at hkk; subst hkk
    have h' := h
    exact absurd rfl (by simp at h'; exact h' k' x hx)

end Owl2Verify.SemWeb.Full.WebAnnotation
