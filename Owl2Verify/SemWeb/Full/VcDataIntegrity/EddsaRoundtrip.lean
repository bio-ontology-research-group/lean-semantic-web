import Owl2Verify.SemWeb.Full.VcDataIntegrity.Eddsa
import Owl2Verify.SemWeb.Full.VcDataIntegrity.JsonLemmas

/-!
# EdDSA cryptosuites: verifying what Create Proof produced

The main theorems: a document secured with the `eddsa-rdfc-2022` (or `eddsa-jcs-2022`) Create
Proof algorithm, attached as the document's `proof`, passes the matching Verify Proof
algorithm and yields the original document, provided

* the key material is consistent (the private key of the verification method signs what its
  retrieved public key verifies: Ed25519 correctness, RFC 8032),
* base58-btc Multibase decoding inverts encoding on the signature (CID 2.4 relies on this; it is
  not proved here, see the coverage file),
* the input document has no `proof` member and the options no `proofValue` member.

The hash function, canonicalization and signature are arbitrary parameters otherwise.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

open Json in
/-- `eddsa-rdfc-2022`: Verify Proof accepts the output of Create Proof. -/
theorem eddsaRdfc_roundtrip (env : EddsaEnv) (kvs okvs : List (String × Json)) (proof : Json)
    (vm pp : String) (sk pk : Bytes) (vmDoc : Json)
    (hd : kvs.all (fun p => p.1 != "proof") = true)
    (ho : okvs.all (fun p => p.1 != "proofValue") = true)
    (hc : eddsaRdfcCreateProof env (.obj kvs) (.obj okvs) = .ok proof)
    (hvm : strOf (.obj okvs) "verificationMethod" = some vm)
    (hpp : strOf (.obj okvs) "proofPurpose" = some pp)
    (hsk : env.privateKey vm = some sk)
    (hret : env.retrieve vm pp = .ok vmDoc)
    (hpk : (strOf vmDoc "publicKeyMultibase").map eddsaPublicKeyBytes = some (.ok pk))
    (hsig : ∀ m, env.ed25519Verify pk m (env.ed25519Sign sk m) = true)
    (hmb : ∀ b, base58MultibaseDecode (multibaseEncode .z b) = some b) :
    eddsaRdfcVerifyProof env ((Json.obj kvs).set "proof" proof) =
      { verified := true, verifiedDocument := some (.obj kvs) } := by
  unfold eddsaRdfcCreateProof at hc
  cases hC : eddsaRdfcProofConfiguration env (.obj kvs) (.obj okvs) with
  | error e => simp [hC, bind, Except.bind] at hc
  | ok C =>
  cases hT : eddsaRdfcTransformation env (.obj kvs) (.obj okvs) with
  | error e => simp [hC, hT, bind, Except.bind] at hc
  | ok T =>
  have hser : eddsaProofSerialization env (eddsaHashing env T C) (.obj okvs) =
      .ok (env.ed25519Sign sk (eddsaHashing env T C)) := by
    simp [eddsaProofSerialization, hvm, hsk, bind, Except.bind, pure, Except.pure]
  simp only [hC, hT, hser, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  have hdel := del_set_fresh kvs "proof" ((Json.obj okvs).set "proofValue"
    (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C))))) hd
  have hget := get_set_same kvs "proof" ((Json.obj okvs).set "proofValue"
    (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C)))))
  have hopt := del_set_fresh okvs "proofValue"
    (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C)))) ho
  have hpv : strOf ((Json.obj okvs).set "proofValue"
      (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C))))) "proofValue" =
      some (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C))) := by
    simp [strOf, get_set_same, Json.asStr?]
  have hver : eddsaProofVerification env (eddsaHashing env T C)
      (env.ed25519Sign sk (eddsaHashing env T C)) (.obj okvs) = true := by
    unfold eddsaProofVerification
    rw [hvm, hpp]
    simp only [hret]
    rw [hpk]
    exact hsig _
  unfold eddsaRdfcVerifyProof
  simp only [hdel, hget, Option.getD_some, hopt, hpv, Option.bind_some, hmb, hT, hC, hver,
    bind, Except.bind, pure, Except.pure]

open Json in
/-- `eddsa-jcs-2022`: Verify Proof accepts the output of Create Proof.  Besides the hypotheses
of the RDFC version: the options carry no `@context` (Create Proof step 2 adds the document's),
the document has no duplicate member names (Verify Proof step 4.2 sets `@context` again), and
its `@context` passes the "starts with" comparison of step 4.1 against itself (true for any
context of nesting depth below 64). -/
theorem eddsaJcs_roundtrip (env : EddsaEnv) (kvs okvs : List (String × Json)) (proof : Json)
    (vm pp : String) (sk pk : Bytes) (vmDoc : Json)
    (hd : kvs.all (fun p => p.1 != "proof") = true)
    (hnd : (kvs.map (·.1)).Nodup)
    (hpre : ∀ c, (Json.obj kvs).get? "@context" = some c → contextStartsWith (some c) c = true)
    (ho : okvs.all (fun p => p.1 != "proofValue") = true)
    (hoc : okvs.all (fun p => p.1 != "@context") = true)
    (hc : eddsaJcsCreateProof env (.obj kvs) (.obj okvs) = .ok proof)
    (hvm : strOf (.obj okvs) "verificationMethod" = some vm)
    (hpp : strOf (.obj okvs) "proofPurpose" = some pp)
    (hsk : env.privateKey vm = some sk)
    (hret : env.retrieve vm pp = .ok vmDoc)
    (hpk : (strOf vmDoc "publicKeyMultibase").map eddsaPublicKeyBytes = some (.ok pk))
    (hsig : ∀ m, env.ed25519Verify pk m (env.ed25519Sign sk m) = true)
    (hmb : ∀ b, base58MultibaseDecode (multibaseEncode .z b) = some b) :
    eddsaJcsVerifyProof env ((Json.obj kvs).set "proof" proof) =
      { verified := true, verifiedDocument := some (.obj kvs) } := by
  -- the proof options after Create Proof step 2
  obtain ⟨l, hl, hlpv⟩ : ∃ l, withDocContext (.obj kvs) (.obj okvs) = .obj l ∧
      l.all (fun p => p.1 != "proofValue") = true := by
    unfold withDocContext
    cases (Json.obj kvs).get? "@context" with
    | none => exact ⟨okvs, rfl, ho⟩
    | some c => exact set_keeps_absent okvs "@context" "proofValue" c (by decide) ho
  have hsame : ∀ k, k ≠ "@context" → (Json.obj l).get? k = (Json.obj okvs).get? k := by
    intro k hk
    rw [← hl]
    unfold withDocContext
    cases (Json.obj kvs).get? "@context" with
    | none => rfl
    | some c => exact get_set_other okvs "@context" k c hk
  have hvm' : strOf (.obj l) "verificationMethod" = some vm := by
    simp only [strOf] at hvm ⊢; rw [hsame _ (by decide)]; exact hvm
  have hpp' : strOf (.obj l) "proofPurpose" = some pp := by
    simp only [strOf] at hpp ⊢; rw [hsame _ (by decide)]; exact hpp
  have htr : ∀ T, eddsaJcsTransformation env (.obj kvs) (.obj okvs) = .ok T →
      eddsaJcsTransformation env (.obj kvs) (.obj l) = .ok T := by
    intro T h
    unfold eddsaJcsTransformation transformCheckLiteral strOf at h ⊢
    rw [hsame _ (by decide), hsame _ (by decide)]
    exact h
  unfold eddsaJcsCreateProof at hc
  dsimp only at hc
  rw [hl] at hc
  cases hC : eddsaJcsProofConfiguration env (.obj l) with
  | error e => simp [hC, bind, Except.bind] at hc
  | ok C =>
  cases hT : eddsaJcsTransformation env (.obj kvs) (.obj okvs) with
  | error e => simp [hC, hT, bind, Except.bind] at hc
  | ok T =>
  have hser : eddsaProofSerialization env (eddsaHashing env T C) (.obj okvs) =
      .ok (env.ed25519Sign sk (eddsaHashing env T C)) := by
    simp [eddsaProofSerialization, hvm, hsk, pure, Except.pure]
  simp only [hC, hT, hser, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  have hT' := htr T hT
  have hdel := del_set_fresh kvs "proof" ((Json.obj l).set "proofValue"
    (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C))))) hd
  have hget := get_set_same kvs "proof" ((Json.obj l).set "proofValue"
    (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C)))))
  have hopt := del_set_fresh l "proofValue"
    (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C)))) hlpv
  have hpv : strOf ((Json.obj l).set "proofValue"
      (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C))))) "proofValue" =
      some (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C))) := by
    simp [strOf, get_set_same, Json.asStr?]
  have hver : eddsaProofVerification env (eddsaHashing env T C)
      (env.ed25519Sign sk (eddsaHashing env T C)) (.obj l) = true := by
    unfold eddsaProofVerification
    rw [hvm', hpp']
    simp only [hret]
    rw [hpk]
    exact hsig _
  have hctxS : ((Json.obj kvs).set "proof" ((Json.obj l).set "proofValue"
      (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C)))))).get? "@context" =
      (Json.obj kvs).get? "@context" := get_set_other kvs "proof" "@context" _ (by decide)
  -- the context step (4) gives back the document
  have hstep4 : jcsContextStep ((Json.obj kvs).set "proof" ((Json.obj l).set "proofValue"
      (.str (multibaseEncode .z (env.ed25519Sign sk (eddsaHashing env T C)))))) (Json.obj kvs)
      (Json.obj l) = some (Json.obj kvs) := by
    unfold jcsContextStep
    rw [hctxS]
    revert hl
    unfold withDocContext
    cases hk : (Json.obj kvs).get? "@context" with
    | none =>
      intro hl
      simp only at hl
      injection hl with hl
      subst hl
      have : (Json.obj okvs).get? "@context" = none := by
        simp only [get_obj, Option.map_eq_none_iff, List.find?_eq_none]
        intro x hx hxk
        have := List.all_eq_true.mp hoc x hx
        simp_all
      simp [this]
    | some c =>
      intro hl
      simp only at hl
      rw [← hl, get_set_same]
      simp only [hpre c hk, ite_true, set_self kvs "@context" c hnd hk]
  unfold eddsaJcsVerifyProof
  simp only [hdel, hget, Option.getD_some, hopt, hpv, Option.bind_some, hmb]
  rw [hstep4]
  simp only [hT', hC, hver, bind, Except.bind, pure, Except.pure]

end Owl2Verify.SemWeb.Full.VcDataIntegrity
