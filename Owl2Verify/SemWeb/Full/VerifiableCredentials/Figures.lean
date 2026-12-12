import Owl2Verify.SemWeb.Full.VerifiableCredentials.Violations

/-!
# Verifiable Credentials Data Model v2.0: validation of the information graphs (Figures 2 to
15), of the verification algorithm (7.1) with a toy securing mechanism, and of the integrity
check of related resources (5.3).
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials.Figures
open Owl2Verify.SemWeb.Full.VerifiableCredentials
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## Information graphs (3.1, 3.2, 3.3, 5.12, appendix D) -/

def pat : Node := .iri "did:example:pat"
def sam : Node := .iri "did:example:sam"
def ex (s : String) : String := "https://example.org/" ++ s

/-- Figure 3: Pat is an alum of "Example University". -/
def fig3 : Graph := [⟨pat, ex "alumniOf", .lit "Example University" "http://www.w3.org/2001/XMLSchema#string" none⟩]
/-- Figure 4: Pat knows Sam and Sam is employed as a professor. -/
def fig4 : Graph := fig3 ++ [⟨pat, ex "knows", .node sam⟩, ⟨sam, ex "employedAs", .lit "professor" "http://www.w3.org/2001/XMLSchema#string" none⟩]
theorem fig4_has_three_claims : fig4.length = 3 := by decide
/-- Figure 11: Pat is over 21. -/
def fig11 : Graph := [⟨pat, ex "ageOver", .lit "21" "http://www.w3.org/2001/XMLSchema#integer" none⟩]

def vcNode : Node := .iri "urn:uuid:vc1"
def vc2Node : Node := .iri "urn:uuid:vc2"
def vpNode : Node := .iri "urn:uuid:vp1"
def gVc : Node := .iri "urn:uuid:g-vc1"
def gVc2 : Node := .iri "urn:uuid:g-vc2"
def gPrfVc : Node := .iri "urn:uuid:g-proof-vc1"
def gPrfVc2 : Node := .iri "urn:uuid:g-proof-vc2"
def gPrfVp : Node := .iri "urn:uuid:g-proof-vp"
def ty (n : Node) (t : String) : Claim := ⟨n, rdfTypeIri, .node (.iri (credNs ++ t))⟩
def prf (n g : Node) : Claim := ⟨n, secNs ++ "proof", .node g⟩
def proofBody : Graph := [⟨.blank "p", rdfTypeIri, .node (.iri (secNs ++ "DataIntegrityProof"))⟩]

/-- Figure 6: a credential with an embedded proof: two information graphs. -/
def fig6 : Dataset := ⟨[ty vcNode "VerifiableCredential", prf vcNode gPrfVc], [(gPrfVc, proofBody)]⟩
/-- Figure 7: the same credential secured by JOSE: one information graph. -/
def fig7 : Dataset := ⟨[ty vcNode "VerifiableCredential"], []⟩
/-- Figure 9: a presentation with one credential: four information graphs. -/
def fig9 : Dataset :=
  ⟨[ty vpNode "VerifiablePresentation", ⟨vpNode, credNs ++ "verifiableCredential", .node gVc⟩, prf vpNode gPrfVp],
   [(gVc, [ty vcNode "VerifiableCredential", prf vcNode gPrfVc]), (gPrfVc, proofBody), (gPrfVp, proofBody)]⟩
/-- Figure 10: the presentation with an enveloping proof: two information graphs, the credential
graph holding an `EnvelopedVerifiableCredential`. -/
def fig10 : Dataset :=
  ⟨[ty vpNode "VerifiablePresentation", ⟨vpNode, credNs ++ "verifiableCredential", .node gVc⟩],
   [(gVc, [ty vcNode "EnvelopedVerifiableCredential"])]⟩
/-- Figure 14: a presentation with two credentials: six information graphs. -/
def fig14 : Dataset :=
  ⟨[ty vpNode "VerifiablePresentation", ⟨vpNode, credNs ++ "verifiableCredential", .node gVc⟩,
    ⟨vpNode, credNs ++ "verifiableCredential", .node gVc2⟩, prf vpNode gPrfVp],
   [(gVc, [ty vcNode "VerifiableCredential", prf vcNode gPrfVc]), (gPrfVc, proofBody),
    (gVc2, [ty vc2Node "VerifiableCredential", prf vc2Node gPrfVc2]), (gPrfVc2, proofBody), (gPrfVp, proofBody)]⟩

theorem fig6_counts : (fig6.graphCount == 2 && fig6.isCredentialDataset) = true := by decide
theorem fig7_counts : (fig7.graphCount == 1 && fig7.isCredentialDataset) = true := by decide
theorem fig9_counts : (fig9.graphCount == 4 && fig9.isPresentationDataset) = true := by decide
theorem fig10_counts : (fig10.graphCount == 2 && fig10.isPresentationDataset) = true := by decide
theorem fig14_counts : (fig14.graphCount == 6 && fig14.isPresentationDataset) = true := by decide
/-- 5.13: the mechanism secures the default graph, the credential graph and its proof graph,
but not the proof graph of the presentation itself. -/
theorem fig9_to_secure : (fig9.graphsToSecure == [none, some gVc, some gPrfVc]) = true := by decide
theorem fig14_to_secure : fig14.graphsToSecure.length = 5 := by decide
/-- 5.12: equal blank labels in two credential graphs stay distinct once scoped by graph name. -/
theorem graphs_do_not_mix : (scopeNode (some gVc) (.blank "b0") == scopeNode (some gVc2) (.blank "b0")) = false := by decide
/-- A presentation dataset whose credential graph holds two credentials is not well formed. -/
theorem two_credentials_in_one_graph :
    (Dataset.isPresentationDataset
      ⟨[ty vpNode "VerifiablePresentation", ⟨vpNode, credNs ++ "verifiableCredential", .node gVc⟩],
       [(gVc, [ty vcNode "VerifiableCredential", ty vc2Node "VerifiableCredential"])]⟩) = false := by decide


/-! ## The verification algorithm with a toy securing mechanism

The mechanism below only checks that a `proofValue` is present; it stands for "some mechanism"
and proves nothing about cryptography.  The point is the algorithm around it. -/

def toyMech : SecuringMechanism where
  mediaTypes := ["application/vc"]
  expects := .map
  verifyProof := fun _ d =>
    match d with
    | .map j =>
      match j.get? "proof" with
      | some p => some { verified := (p.get? "proofValue").isSome, verifiedDocument := j.del "proof", mediaType := "application/vc" }
      | none => some { verified := false, verifiedDocument := j, mediaType := "application/vc" }
    | .bytes _ => none

/-- A tiny "JSON parser": three canned inputs. -/
def toyParse : List UInt8 → Option Json
  | [1] => some Violations.okBaseSecured
  | [2] => some Violations.okBase
  | [3] => some (Violations.okBaseSecured.del "issuer")
  | _ => none

def toyVerifier : Verifier := ⟨refEnv, [toyMech], toyParse⟩

theorem verify_ok : ((toyVerifier.verify "application/vc" [1]).status
    && (toyVerifier.verify "application/vc" [1]).errors.isEmpty) = true := by decide
theorem verify_no_proof : ((!(toyVerifier.verify "application/vc" [2]).status)
    && (toyVerifier.verify "application/vc" [2]).errors.any (fun e => e.type == ProblemType.cryptographicSecurityError.url)) = true := by decide
theorem verify_nonconforming : ((!(toyVerifier.verify "application/vc" [3]).status)
    && (toyVerifier.verify "application/vc" [3]).document.isNone
    && (toyVerifier.verify "application/vc" [3]).errors.any (fun e => e.type == ProblemType.malformedValueError.url && e.path == some ["issuer"])) = true := by decide
theorem verify_unparsable : ((toyVerifier.verify "application/vc" [9]).errors.any (fun e => e.type == ProblemType.parsingError.url)) = true := by decide
theorem verify_unknown_media_type : ((toyVerifier.verify "application/vp" [1]).status = false) := by decide

/-- 7.2: the problem types are URLs. -/
theorem problem_types_are_urls : (ProblemType.all.all (fun t => approxIsUrl t.url)) = true := by decide
theorem problem_type_urls : (ProblemType.cryptographicSecurityError.url == "https://www.w3.org/TR/vc-data-model#CRYPTOGRAPHIC_SECURITY_ERROR") = true := by decide

/-- The toy mechanism satisfies the interface requirements of 5.13 (the isolation requirement
only for the canned documents is not needed: it holds for every document, proved by cases). -/
theorem Json.has_del (j : Json) (k : String) : (j.del k).has k = false := by
  cases j with
  | obj kvs =>
    simp only [Json.del, Json.has, Json.get?]
    simp [List.find?_eq_none]
  | _ => simp [Json.del, Json.has, Json.get?]

theorem toyMech_lawful : toyMech.Lawful := by
  refine ⟨?_, ?_, ?_⟩
  · intro mt d r h hv
    cases d with
    | bytes b => simp [toyMech] at h
    | map j =>
      simp only [toyMech] at h
      cases hp : j.get? "proof" with
      | none => simp [hp] at h; subst h; simp at hv
      | some p => simp [hp] at h; subst h; exact Json.has_del j "proof"
  · intro mt d r h
    cases d with
    | bytes b => simp [toyMech] at h
    | map j => simp [toyMech]
  · intro mt d r h
    cases d with
    | bytes b => simp [toyMech] at h
    | map j =>
      simp only [toyMech] at h
      cases hp : j.get? "proof" with
      | none => simp [hp] at h; subst h; show approxIsMediaType "application/vc" = true; decide
      | some p => simp [hp] at h; subst h; show approxIsMediaType "application/vc" = true; decide

/-- The soundness theorem applied: a positive verification yields a conforming document (checked
as in step 4, `stepEnv`; completion pass). -/
theorem toy_sound : ∃ d, (toyVerifier.verify "application/vc" [1]).document = some d ∧ checkDocument toyVerifier.stepEnv d = [] :=
  toyVerifier.verify_sound "application/vc" [1] (by decide)

/-! ## Related resource integrity (5.3) with a toy hash -/

/-- A stand-in "hash": the sum of the bytes (not a hash function; it only exercises the check). -/
def toyAccess : ResourceAccess where
  fetch := fun u => if u == "https://example.org/x" then some [1, 2, 3] else none
  digest := fun _ b => b.foldl (fun a x => a + x.toNat) 0


end Owl2Verify.SemWeb.Full.VerifiableCredentials.Figures
