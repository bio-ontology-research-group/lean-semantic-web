import Owl2Verify.SemWeb.Full.LdPatch.Conformance

/-!
# LD Patch: the HTTP layer of a conforming server (Section 3, 4.3.8)

Section 3: "A conforming LD Patch server is a system capable of processing an LD Patch document
through an HTTP PATCH request as defined in LDP PATCH [LDP]. It MUST handle errors as defined in
the Error Handling section." 4.3.8: "the server MUST apply the entire set of changes atomically
and never provide (e.g., in response to a GET during this operation) a partially modified
representation ... In the case LD Patch operations fail to be applied, Error Handling, Section 2
of [RFC5789] specifies the error codes to be used."

What LDP and RFC 5789 decide on their own (whether the request is allowed on the resource,
conditional requests, conflicting state, the success code 200 or 204) is the argument
`HttpLayer`. Requests whose body is not of the LD Patch media type are answered 415
(RFC 5789 2.2 "Unsupported patch document"). The rest is LD Patch: `serve` (4.3.8).
A server is a state machine over the target graph with GET and PATCH requests; every GET
returns a graph that is the result of complete patches only (`gets_committed`).
-/

namespace Owl2Verify.SemWeb.Full.LdPatch

/-- An HTTP PATCH request (RFC 5789) on the target resource: its IRI, the `Content-Type` of the
patch document, the other header fields, and the document. -/
structure PatchRequest where
  target : Text
  contentType : Text
  headers : List (Text × Text)
  body : Text

/-- What LDP PATCH and RFC 5789 Section 2.2 decide outside LD Patch: an error code before the
patch is processed (e.g. 404, 405 if the resource does not allow PATCH, 409 Conflicting state,
412 for a failed precondition), and the success code (RFC 5789 2.1: 200 with a body or 204). -/
structure HttpLayer where
  precheck : PatchRequest → Graph → Option Nat
  successCode : Nat
  successCode_2xx : 200 ≤ successCode ∧ successCode < 300

/-- The reference server over the HTTP layer. -/
def httpServe (H : HttpLayer) (env : Env) (r : PatchRequest) (G : Graph) : Response :=
  match H.precheck r G with
  | some c => ⟨c, G⟩
  | none =>
    if r.contentType = mediaType then
      let res := serve env r.target G r.body
      if res.code = 200 then ⟨H.successCode, res.graph⟩ else res
    else ⟨415, G⟩

/-- Section 3 with 4.3.8 and RFC 5789 2.2: an HTTP server conforms if it answers the HTTP
layer's errors with the graph unchanged, a document of another media type with 415 and the
graph unchanged, and an LD Patch document as `ConformingServer` requires (400 for a parse
failure, the 4.3.8 code for an execution failure, both with the graph unchanged; a 2xx code
and the processor's result on success). -/
def ConformingHttpServer (H : HttpLayer) (env : Env) (srv : PatchRequest → Graph → Response) : Prop :=
  ∀ r G,
    (∀ c, H.precheck r G = some c → srv r G = ⟨c, G⟩) ∧
    (H.precheck r G = none → r.contentType ≠ mediaType → srv r G = ⟨415, G⟩) ∧
    (H.precheck r G = none → r.contentType = mediaType →
      ((∃ e, parse env r.target r.body = .error e) → srv r G = ⟨400, G⟩) ∧
      (∀ p e, parse env r.target r.body = .ok p → applyPatch G p = .error e → srv r G = ⟨e.code, G⟩) ∧
      (∀ p G', parse env r.target r.body = .ok p → applyPatch G p = .ok G' →
        200 ≤ (srv r G).code ∧ (srv r G).code < 300 ∧ Iso (srv r G).graph G'))

theorem EErr.code_ne_200 (e : EErr) : e.code ≠ 200 := by cases e <;> simp [EErr.code]

theorem httpServe_conforms (H : HttpLayer) (env : Env) : ConformingHttpServer H env (httpServe H env) := by
  intro r G
  refine ⟨fun c hc => by simp [httpServe, hc], fun hn hct => by simp [httpServe, hn, hct], fun hn hct => ?_⟩
  obtain ⟨h1, h2, h3⟩ := serve_conforms env r.target G r.body
  refine ⟨fun he => ?_, fun p e hp ha => ?_, fun p G' hp ha => ?_⟩
  · have := h1 he
    simp [httpServe, hn, hct, this]
  · have := h2 p e hp ha
    simp [httpServe, hn, hct, this, EErr.code_ne_200]
  · have hs := serve_ok env r.target G r.body p G' hp ha
    simp only [httpServe, hn, hct, if_true, hs]
    exact ⟨H.successCode_2xx.1, H.successCode_2xx.2, iso_refl G'⟩

/-! ## Atomicity against concurrent GETs -/

/-- Requests to the target resource: a GET of its representation or a PATCH. -/
inductive HttpReq where
  | get
  | patch (r : PatchRequest)

/-- One step of the server: a GET answers the current graph; a PATCH answers the response
and leaves its graph as the new state. -/
def httpStep (H : HttpLayer) (env : Env) (G : Graph) : HttpReq → Graph × Option Graph
  | .get => (G, some G)
  | .patch r => ((httpServe H env r G).graph, none)

/-- Run requests in the order the server serialises them; the GET answers. -/
def httpRun (H : HttpLayer) (env : Env) : Graph → List HttpReq → List Graph
  | _, [] => []
  | G, q :: qs =>
    let s := httpStep H env G q
    s.2.toList ++ httpRun H env s.1 qs

/-- The graphs a run passes through: the initial one and the result of each PATCH as a whole
(the graph unchanged for a failed PATCH, the processor's complete result for a successful
one). -/
def committed (H : HttpLayer) (env : Env) : Graph → List HttpReq → List Graph
  | G, [] => [G]
  | G, .get :: qs => committed H env G qs
  | G, .patch r :: qs => G :: committed H env (httpServe H env r G).graph qs

theorem committed_head (H : HttpLayer) (env : Env) (G : Graph) : ∀ qs, G ∈ committed H env G qs
  | [] => by simp [committed]
  | .get :: qs => by simp only [committed]; exact committed_head H env G qs
  | .patch r :: qs => by simp [committed]

/-- 4.3.8: "never provide (e.g., in response to a GET during this operation) a partially
modified representation": every GET answer is the initial graph or the graph after complete
PATCHes. -/
theorem gets_committed (H : HttpLayer) (env : Env) :
    ∀ (qs : List HttpReq) (G g : Graph), g ∈ httpRun H env G qs → g ∈ committed H env G qs
  | [], _, _, h => by simp [httpRun] at h
  | .get :: qs, G, g, h => by
    simp only [httpRun, httpStep, Option.toList, List.singleton_append, List.mem_cons] at h
    simp only [committed]
    rcases h with rfl | h
    · exact committed_head H env g qs
    · exact gets_committed H env qs G g h
  | .patch r :: qs, G, g, h => by
    simp only [httpRun, httpStep, Option.toList, List.nil_append] at h
    simp only [committed, List.mem_cons]
    exact Or.inr (gets_committed H env qs _ g h)

/-- 4.3.8: "If the entire patch document cannot be successfully applied ... the server MUST NOT
apply any of the changes": a PATCH answered with an error code leaves the graph as it was. -/
theorem httpServe_atomic (H : HttpLayer) (env : Env) (r : PatchRequest) (G : Graph)
    (h : ¬ (200 ≤ (httpServe H env r G).code ∧ (httpServe H env r G).code < 300)) :
    (httpServe H env r G).graph = G := by
  unfold httpServe at h ⊢
  split
  · rfl
  · split
    · dsimp only at h ⊢
      split
      · have h2 := H.successCode_2xx
        simp [*] at h
      · exact serve_atomic env r.target G r.body (by assumption)
    · rfl

/-- A sample HTTP layer: everything allowed, 204 on success. -/
def sampleHttp : HttpLayer := ⟨fun _ _ => none, 204, by decide⟩

/-- A document of another media type gets 415; an LD Patch document is applied, answered 204;
a GET before and after sees the graph before and after. -/
example :
    let r : PatchRequest := ⟨cps! "http://example.org/a", mediaType, [], cps! "Add { <#x> <#p> \"v\" } ."⟩
    (httpServe sampleHttp sampleEnv { r with contentType := txt "text/turtle" } []).code = 415 ∧
    (httpServe sampleHttp sampleEnv r []).code = 204 ∧
    (httpRun sampleHttp sampleEnv [] [.get, .patch r, .get]).map List.length = [0, 1] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.LdPatch
