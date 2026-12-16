import Owl2Verify.SemWeb.Full.LdPatch.Theorems

/-!
# LD Patch: conformance classes (Section 3) and the media type registration (Appendix B)

Section 3 names four conformance classes: LD Patch documents, parsers, processors, servers.
Documents are `ConformingDocument` (`Parser.lean`). Here: processors and servers as
properties of arbitrary functions, with the reference implementations proved to satisfy them,
and the constants of Section 3 and Appendix B.
-/

namespace Owl2Verify.SemWeb.Full.LdPatch

/-- Section 3: "This specification defines conformance criteria for: LD Patch documents, LD
Patch parsers, LD Patch processors, LD Patch servers". -/
inductive ConformanceClass where
  | document
  | parser
  | processor
  | server
  deriving DecidableEq, Repr

/-- Section 3: "A conforming LD Patch parser is a system capable of parsing LD Patch documents.
The resulting abstract concept is called a Linked Data patch". Read as: on every conforming
document it yields the patch of the reference parser (up to the names of the patch's own
fresh blank nodes, which are not observable; here equality is required, a stronger reading),
and it rejects every other text. -/
def ConformingParser (env : Env) (prs : Text → Text → Option Patch) : Prop :=
  ∀ target doc, (∀ p, parse env target doc = .ok p → prs target doc = some p) ∧
    ((∃ e, parse env target doc = .error e) → prs target doc = none)

theorem parse_conforms (env : Env) :
    ConformingParser env (fun t d => match parse env t d with | .ok p => some p | .error _ => none) := by
  intro target doc
  constructor
  · intro p h; simp [h]
  · intro ⟨e, h⟩; simp [h]

/-- Section 3: "A conforming LD Patch processor is a system capable of executing a Linked Data
patch against an RDF Graph and whose semantics follow the ones defined in the LD Patch
Semantics section. It would either return a new graph or update the input graph in place."
Read as: it fails exactly when the reference semantics fails, and otherwise returns a graph
isomorphic to the reference result (the names of new blank nodes are not fixed by Section 4). -/
def ConformingProcessor (proc : Graph → Patch → Option Graph) : Prop :=
  ∀ G p, (∀ G', applyPatch G p = .ok G' → ∃ G'', proc G p = some G'' ∧ Iso G'' G') ∧
    ((∃ e, applyPatch G p = .error e) → proc G p = none)

/-- The identity renaming witnesses `Iso G G` when blank nodes are mapped to themselves. -/
def idRen (G : Graph) : List (BNode × BNode) := G.bnodes.map fun b => (b, b)

theorem lookup_idRen (l : List BNode) (b : BNode) (h : b ∈ l) :
    (l.map fun b => (b, b)).lookup b = some b := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      simp only [List.map_cons, List.lookup]
      by_cases hx : b = x
      · subst hx; simp
      · have : (b == x) = false := by simp [hx]
        rw [this]
        cases h with
        | head => exact absurd rfl hx
        | tail _ h => exact ih h

theorem term_rename_id (G : Graph) (x : Term) (hx : x.bnodes ⊆ G.bnodes) :
    x.rename (idRen G) = x := by
  cases x with
  | bnode b =>
      have hb : b ∈ G.bnodes := hx (by simp [Term.bnodes])
      simp [Term.rename, idRen, lookup_idRen _ _ hb]
  | iri _ => rfl
  | lit _ _ => rfl

theorem triple_bnodes_sub (G : Graph) (t : Triple) (ht : t ∈ G) :
    t.s.bnodes ⊆ G.bnodes ∧ t.p.bnodes ⊆ G.bnodes ∧ t.o.bnodes ⊆ G.bnodes := by
  have key : ∀ b, b ∈ t.bnodes → b ∈ G.bnodes := by
    intro b hb
    unfold Graph.bnodes
    rw [mem_dedup]
    exact List.mem_flatMap.2 ⟨t, ht, hb⟩
  refine ⟨fun b hb => key b ?_, fun b hb => key b ?_, fun b hb => key b ?_⟩ <;>
    simp [Triple.bnodes, hb]

theorem rename_idRen (G : Graph) : G.map (Triple.rename (idRen G)) = G := by
  have : ∀ t ∈ G, Triple.rename (idRen G) t = t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := triple_bnodes_sub G t ht
    simp [Triple.rename, term_rename_id G _ h1, term_rename_id G _ h2,
      term_rename_id G _ h3]
  conv => rhs; rw [← List.map_id G]
  exact List.map_congr_left this

theorem setEq_refl {α : Type} [DecidableEq α] (xs : List α) : setEq xs xs = true := by
  simp [setEq]

/-- Every graph is isomorphic to itself by the identity renaming. -/
theorem iso_refl (G : Graph) : Iso G G := by
  refine ⟨idRen G, ?_⟩
  unfold isoBy
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply List.all_eq_true.2
    intro b hb
    simp [idRen, lookup_idRen _ _ hb]
  · apply List.all_eq_true.2
    intro b hb
    apply List.all_eq_true.2
    intro b' hb'
    simp only [idRen, lookup_idRen _ _ hb, lookup_idRen _ _ hb', Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, Option.some.injEq]
    by_cases h : b = b'
    · exact Or.inl h
    · exact Or.inr h
  · rw [rename_idRen]; exact setEq_refl G

/-- The reference processor (`applyPatch`) conforms. -/
theorem applyPatch_conforms :
    ConformingProcessor (fun G p => match applyPatch G p with | .ok G' => some G' | .error _ => none) := by
  intro G p
  constructor
  · intro G' h; exact ⟨G', by simp [h], iso_refl G'⟩
  · intro ⟨e, h⟩; simp [h]

/-- Section 3: "A conforming LD Patch server is a system capable of processing an LD Patch
document through an HTTP PATCH request as defined in LDP PATCH [LDP]. It MUST handle errors as
defined in the Error Handling section." Read (4.3.8) as: a parse failure is answered 400 with
the graph unchanged; an execution failure with the code of 4.3.8 and the graph unchanged
(atomicity); a successful patch with a 2xx code and a graph isomorphic to the processor's
result. The HTTP and LDP layers (methods, headers, `Accept-Patch`, ETags, the other status
codes of RFC 5789 Section 2.2) are not modelled. -/
def ConformingServer (env : Env) (srv : Text → Graph → Text → Response) : Prop :=
  ∀ target G doc,
    ((∃ e, parse env target doc = .error e) → srv target G doc = ⟨400, G⟩) ∧
    (∀ p e, parse env target doc = .ok p → applyPatch G p = .error e →
       srv target G doc = ⟨e.code, G⟩) ∧
    (∀ p G', parse env target doc = .ok p → applyPatch G p = .ok G' →
       200 ≤ (srv target G doc).code ∧ (srv target G doc).code < 300 ∧ Iso (srv target G doc).graph G')

/-- The reference server conforms. -/
theorem serve_conforms (env : Env) : ConformingServer env (serve env) := by
  intro target G doc
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨e, h⟩; unfold serve; rw [h]
  · intro p e hp ha; unfold serve; rw [hp]; simp only []; rw [ha]
  · intro p G' hp ha
    rw [serve_ok env target G doc p G' hp ha]
    exact ⟨Nat.le_refl 200, by show (200 : Nat) < 300; decide, iso_refl G'⟩

/-! ## Constants -/

/-- Section 3: "The IRI that identifies the LD Patch format is:
http://www.w3.org/ns/formats/LD_Patch." -/
def formatIri : Text := txt "http://www.w3.org/ns/formats/LD_Patch"

/-- Appendix B: "The Internet Media Type / MIME Type for LD Patch is "text/ldpatch"." -/
def mediaType : Text := txt "text/ldpatch"

/-- Appendix B: Type name "text", Subtype name "ldpatch". -/
def mediaTypeParts : Text × Text := (txt "text", txt "ldpatch")

/-- Appendix B: "It is recommended that LD Patch files have the extension ".ldp" (all
lowercase) on all platforms." -/
def fileExtension : Text := txt ".ldp"

/-- Appendix B: "... Macintosh HFS file systems be given a file type of "TEXT"." -/
def macFileType : Text := txt "TEXT"

/-- Appendix B, optional parameter `charset`: "If present, the value of charset is always
UTF-8"; "The encoding is always UTF-8." -/
def charsetOk (c : Text) : Bool := c == txt "UTF-8"

/-- Appendix B, magic number: "LD Patch documents may have the string '@prefix' (case
sensitive) near the beginning of the document." (A permission, so only the string.) -/
def magic : Text := txt "@prefix"

theorem mediaType_parts : mediaTypeParts.1 ++ txt "/" ++ mediaTypeParts.2 = mediaType := by
  decide

/-- Appendix B: "The encoding is always UTF-8 [UTF-8]". A document as transferred is a sequence
of octets; the decoding of UTF-8 (RFC 3629) is the argument `decodeUtf8` (`none`: not valid
UTF-8). The octets conform if they decode to a conforming document. -/
def ConformingDocumentBytes (env : Env) (decodeUtf8 : List Nat → Option Text)
    (target : Text) (octets : List Nat) : Prop :=
  ∃ doc, decodeUtf8 octets = some doc ∧ ConformingDocument env target doc

/-- Octets that do not decode are not a conforming document. -/
theorem not_conformingBytes_of_undecodable (env : Env) (decodeUtf8 : List Nat → Option Text)
    (target : Text) (octets : List Nat) (h : decodeUtf8 octets = none) :
    ¬ ConformingDocumentBytes env decodeUtf8 target octets := by
  rintro ⟨d, hd, _⟩
  rw [h] at hd
  cases hd

/-- Check with the identity decoder (the ASCII fragment of UTF-8) on a one-statement document. -/
example : ConformingDocumentBytes sampleEnv (fun o => some o) (cps! "http://example.org/a")
    (cps! "Add { <#x> <#p> \"v\" } .") := by
  have h : (parse sampleEnv (cps! "http://example.org/a")
      (cps! "Add { <#x> <#p> \"v\" } .")).toOption.isSome = true := by decide +kernel
  cases hp : parse sampleEnv (cps! "http://example.org/a") (cps! "Add { <#x> <#p> \"v\" } .") with
  | error e => rw [hp] at h; simp [Except.toOption] at h
  | ok p => exact ⟨_, rfl, p, hp⟩

end Owl2Verify.SemWeb.Full.LdPatch
