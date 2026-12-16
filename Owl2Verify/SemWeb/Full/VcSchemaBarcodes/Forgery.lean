import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Common
/-!
  Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Forgery

  Verifiable Credential Forgery Defense v1.0, W3C Working Draft, 25 August 2026
  (https://www.w3.org/TR/2026/WD-vc-forgery-defense-1.0-20260825/).  A draft.

  Normative content, in document order: 2 Conformance, 3 Terminology (witness, witness list,
  witness list credential / entry, seed, index, length, count, encoded witnesses, the three
  modes), 4.1 Witness List Credential and 4.1.1 its properties, 4.2 Witness List Entry,
  5.1 Generate Witness List, 5.2 Generate Witness List Credential, 5.3 Verify a Credential
  Witness, 6 Usage Modes (6.1 implicit, 6.2 explicit with 6.2.1, 6.3 standalone), the MUST /
  SHOULD statements of sections 7 and 8 (not marked non-normative), 9 JSON-LD context.

  PARAMETERS: SHA-256 (`hash`), proof verification and signing of credentials, URL syntax,
  dereferencing, the issuer's discovery mechanism of implicit mode, and the random seed
  generator (the seed is an input; its min-entropy is not a property of data).

  5.1 step 4 writes witness `i` (0-based loop) at bit offset `(i − 1) × b`; translated
  literally (`generateLiteral`, which fails at `i = 0`) and in the reading consistent with 4.1.1
  and 5.3 (`generate`, offset `i × b`); the round-trip theorem `verify_generate` is for the
  latter.
-/

namespace Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Forgery

open Owl2Verify.SemWeb.Full.VcSchemaBarcodes
open Json

/-- Delegated operations. -/
structure Env where
  /-- SHA-256 [FIPS-180-4]. -/
  hash : Bytes → Bytes
  /-- [URL] syntax. -/
  isUrl : String → Bool
  /-- 5.3 step 1: "Verify all proofs on the witness list credential". -/
  verifyProofs : Json → Bool
  /-- 5.2 step 3: "Sign the credential". -/
  sign : Json → Json

/-! ## 3 Terminology -/

/-- 3: "witness length ... The default value is 128." -/
def defaultWitnessLength : Nat := 128

/-- 3: witness: "derived from a witness seed and a credential hash by computing
SHA-256(seedBytes || credentialHash), where seedBytes is the UTF-8 encoding of the witness seed,
and taking the most significant witness length bits of the output".  (For `b > 256` the output
has only 256 bits; see Observations.) -/
def witness (env : Env) (seed : String) (credentialHash : Bytes) (b : Nat) : List Bool :=
  (bytesToBits (env.hash (utf8 seed ++ credentialHash))).take b

/-- Zero bits appended to reach a whole number of bytes (the encoding of a bit array as bytes
is not spelled out; most-significant-bit-first, zero padding). -/
def padTo8 (bits : List Bool) : List Bool :=
  bits ++ List.replicate ((8 - bits.length % 8) % 8) false

/-- 3 encoded witnesses / 5.1 step 5: "the multibase-base64url encoding of data, prepended with
the prefix character u". -/
def encodeData (data : List Bool) : String := mbB64uEncode (bitsToBytes (padTo8 data))

/-! ## 4 Data Model -/

/-- 4.1 / 4.1.1: a witness list credential: "The type array of the credential MUST include
WitnessListCredential"; credentialSubject of type WitnessList; "The credentialSubject of a
WitnessList MUST contain the following properties directly":
* witnessSeed: REQUIRED string;
* witnessLength: REQUIRED positive integer, "MUST be at least 32";
* witnessCount: REQUIRED positive integer, "implementations MUST choose a value greater than or
  equal to 131072" (also 8.1);
* encodedWitnesses: REQUIRED Multibase base64url string (`u` header). -/
def witnessListCredentialWF (wlc : Json) : Bool :=
  wlc.hasType "WitnessListCredential" &&
  match wlc.get? "credentialSubject" with
  | none => false
  | some s =>
      s.hasType "WitnessList" &&
      (s.getStr? "witnessSeed").isSome &&
      (match s.getInt? "witnessLength" with
       | some b => decide (32 ≤ b)
       | none => false) &&
      (match s.getInt? "witnessCount" with
       | some n => decide (131072 ≤ n)
       | none => false) &&
      (match s.getStr? "encodedWitnesses" with
       | some e => e.startsWith "u"
       | none => false)

/-- 4.1.1 witnessCount: "determining the expected length of the encoded witnesses value": the
decoded bit array covers `witnessCount × witnessLength` bits and has fewer than 8 more
(read as: whole bytes, zero padding). -/
def encodedLengthOk (wlc : Json) : Bool :=
  match wlc.get? "credentialSubject" with
  | none => false
  | some s =>
      match s.getInt? "witnessLength", s.getInt? "witnessCount", s.getStr? "encodedWitnesses" with
      | some b, some n, some e =>
          match mbB64uDecode e with
          | some bytes => (bytesToBits bytes).length == (padTo8 (List.replicate (n.toNat * b.toNat) false)).length
          | none => false
      | _, _, _ => false

/-- 4.1.1 witnessLength "SHOULD be at least 128"; 7.4 "A minimum of 64 is RECOMMENDED for
credentials of significant value". -/
def witnessLengthShould (wlc : Json) : Bool :=
  match (wlc.get? "credentialSubject").bind (fun s => s.getInt? "witnessLength") with
  | some b => decide (128 ≤ b)
  | none => false

/-- 4.1.1 / 7.3 / 7.6: "Implementations MUST generate a new witnessSeed value each time they
issue a WitnessListCredential"; "issuers MUST regenerate the random witness seed each time they
update a WitnessListCredential": over the history of issued lists, the seeds are pairwise
distinct (the min-entropy and independence requirements are about the generator, not data). -/
def FreshSeeds (history : List Json) : Prop :=
  (history.map (fun w => (w.get? "credentialSubject").bind (fun s => s.getStr? "witnessSeed"))).Nodup

/-- 4.2: a witness list entry: "The type of the entry MUST be WitnessListEntry";
witnessListCredential "REQUIRED. A URL"; witnessIndex "REQUIRED. A positive integer (1-based)";
id OPTIONAL. -/
def witnessListEntryWF (env : Env) (e : Json) : Bool :=
  e.types == ["WitnessListEntry"] &&
  (match e.getStr? "witnessListCredential" with
   | some u => env.isUrl u
   | none => false) &&
  (match e.getInt? "witnessIndex" with
   | some i => decide (0 < i)
   | none => false)

/-- 4.2 witnessIndex: "MUST be greater than 0 and MUST NOT exceed witnessCount" (of the list
the entry references). -/
def entryIndexInRange (e wlc : Json) : Bool :=
  match e.getInt? "witnessIndex", (wlc.get? "credentialSubject").bind (fun s => s.getInt? "witnessCount") with
  | some i, some n => decide (0 < i) && decide (i ≤ n)
  | _, _ => false

/-! ## 5.1 Generate Witness List -/

/-- Pair list elements with their 0-based positions. -/
def indexed {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | k, x :: xs => (k, x) :: indexed (k + 1) xs

/-- 5.1 step 4.4: "Write w into data at bit offset ..., most-significant-bit first"; `none` if
the offset is negative or the write runs past the end of `data`. -/
def writeBitsAt (data : List Bool) (off : Int) (w : List Bool) : Option (List Bool) :=
  if off < 0 then none
  else if off.toNat + w.length > data.length then none
  else some (data.take off.toNat ++ w ++ data.drop (off.toNat + w.length))

/-- 5.1 steps 3-4 with a given offset rule (`offset i b`). -/
def writeAll (env : Env) (offset : Nat → Nat → Int) (seed : String) (b : Nat)
    (hashes : List Bytes) : Option (List Bool) :=
  -- step 3: a zeroed bit array of N × b bits
  let data := List.replicate (hashes.length * b) false
  -- step 4: for i from 0 to N-1
  (indexed 0 hashes).foldl (fun acc p => acc.bind (fun d =>
      -- 4.1 msg, 4.2 hash, 4.3 w
      let w := witness env seed p.2 b
      -- 4.4 write
      writeBitsAt d (offset p.1 b) w)) (some data)

/-- 5.1 AS WRITTEN: inputs the N hashes and b, the seed (step 1, from a CSPRNG: an input here),
steps 2-6; step 4.4 writes at "bit offset (i − 1) × b" for i from 0. -/
def generateLiteral (env : Env) (seed : String) (hashes : List Bytes) (b : Nat) :
    Option (String × String) :=
  (writeAll env (fun i b => ((i : Int) - 1) * b) seed b hashes).map (fun data => (seed, encodeData data))

/-- 5.1 with offset `i × b` (0-based `i`), which puts the witness of witness index `i + 1` at
bits `i × b ... (i + 1) × b − 1`, as 4.1.1 and 5.3 require. -/
def generate (env : Env) (seed : String) (hashes : List Bytes) (b : Nat) :
    Option (String × String) :=
  (writeAll env (fun i b => ((i * b : Nat) : Int)) seed b hashes).map (fun data => (seed, encodeData data))

/-- Observation (possible defect): as written, 5.1 fails for every non-empty list with b > 0:
at i = 0 the offset (0 − 1) × b is negative. -/
theorem generateLiteral_fails (env : Env) (seed : String) (h : Bytes) (hs : List Bytes) (b : Nat)
    (hb : 0 < b) : generateLiteral env seed (h :: hs) b = none := by
  simp only [generateLiteral, writeAll, indexed, List.foldl_cons, Option.bind_some]
  have hneg : (((0 : Nat) : Int) - 1) * (b : Int) < 0 := by
    have : (0 : Int) < b := by exact_mod_cast hb
    simp; omega
  have hw : writeBitsAt (List.replicate ((h :: hs).length * b) false)
      ((((0 : Nat) : Int) - 1) * (b : Int)) (witness env seed h b) = none := by
    simp only [writeBitsAt, hneg, ite_true]
  rw [hw]
  have : ∀ (l : List (Nat × Bytes)),
      l.foldl (fun acc p => acc.bind (fun d =>
        writeBitsAt d (((p.1 : Int) - 1) * (b : Int)) (witness env seed p.2 b))) none = none := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  simpa using this _

/-! ### The written array is the concatenation of the witnesses -/

theorem writeBitsAt_append (A Z w : List Bool) (hw : w.length ≤ Z.length) :
    writeBitsAt (A ++ Z) ((A.length : Nat) : Int) w = some (A ++ w ++ Z.drop w.length) := by
  unfold writeBitsAt
  have h1 : ¬ (((A.length : Nat) : Int) < 0) := by omega
  have h2 : ¬ ((((A.length : Nat) : Int)).toNat + w.length > (A ++ Z).length) := by
    simp; omega
  simp only [h1, h2, ite_false]
  simp [List.drop_append]

/-- Each byte gives 8 bits. -/
theorem bytesToBits_length : ∀ bs : Bytes, (bytesToBits bs).length = 8 * bs.length
  | [] => rfl
  | b :: bs => by
      have ih := bytesToBits_length bs
      simp only [bytesToBits, List.flatMap_cons, List.length_append, List.length_cons] at *
      rw [ih]; simp [byteBits]; omega

/-- Witnesses have `b` bits when the hash has 32 bytes and `b ≤ 256`. -/
theorem witness_length (env : Env) (hH : ∀ m, (env.hash m).length = 32) (seed : String)
    (m : Bytes) (b : Nat) (hb : b ≤ 256) : (witness env seed m b).length = b := by
  unfold witness
  rw [List.length_take, bytesToBits_length, hH]
  omega

/-- The fold of `generate` keeps the invariant "written prefix ++ zeros". -/
theorem writeAll_gen (env : Env) (hH : ∀ m, (env.hash m).length = 32) (seed : String) (b : Nat)
    (hb : b ≤ 256) : ∀ (hs : List Bytes) (k : Nat) (A : List Bool),
    A.length = k * b →
    (indexed k hs).foldl (fun acc p => acc.bind (fun d =>
        writeBitsAt d (((p.1 * b : Nat) : Int)) (witness env seed p.2 b)))
      (some (A ++ List.replicate (hs.length * b) false)) =
    some (A ++ (hs.flatMap (fun m => witness env seed m b)))
  | [], _, A, _ => by simp [indexed]
  | m :: ms, k, A, hA => by
      simp only [indexed, List.foldl_cons, Option.bind_some]
      have hrep : List.replicate ((m :: ms).length * b) false =
          List.replicate b false ++ List.replicate (ms.length * b) false := by
        rw [List.length_cons, Nat.succ_mul, Nat.add_comm, ← List.replicate_append_replicate]
      rw [hrep]
      have hwl := witness_length env hH seed m b hb
      have hk : ((k * b : Nat) : Int) = ((A.length : Nat) : Int) := by rw [hA]
      rw [hk, writeBitsAt_append A _ _ (by simp [hwl])]
      have hdrop : (List.replicate b false ++ List.replicate (ms.length * b) false).drop
          (witness env seed m b).length = List.replicate (ms.length * b) false := by
        rw [hwl]; simp
      rw [hdrop]
      have ih := writeAll_gen env hH seed b hb ms (k + 1) (A ++ witness env seed m b)
        (by simp [hA, hwl, Nat.succ_mul])
      rw [ih]
      simp [List.flatMap_cons, List.append_assoc]

/-- `generate` packs the witnesses one after another. -/
theorem generate_data (env : Env) (hH : ∀ m, (env.hash m).length = 32) (seed : String)
    (hs : List Bytes) (b : Nat) (hb : b ≤ 256) :
    generate env seed hs b = some (seed, encodeData (hs.flatMap (fun m => witness env seed m b))) := by
  unfold generate writeAll
  have := writeAll_gen env hH seed b hb hs 0 [] (by simp)
  simp only [List.nil_append] at this
  simp only [this, Option.map_some]

/-! ## 5.2 Generate Witness List Credential -/

/-- 5.2 step 2: the credentialSubject of the unsigned credential.  ("Run Generate Witness List with inputs N and b":
5.1's inputs are the hashes; `seed`/`enc` are its outputs.) -/
def witnessListSubject (seed : String) (b n : Nat) (enc : String) : Json :=
  .obj [("type", .str "WitnessList"),
        ("witnessSeed", .str seed),
        ("witnessLength", .num b),
        ("witnessCount", .num n),
        ("encodedWitnesses", .str enc)]

/-- 5.2 step 2 (with `witnessListSubject` as credentialSubject). -/
def unsignedWitnessListCredential (seed : String) (b n : Nat) (enc : String) : Json :=
  .obj [("type", .arr [.str "VerifiableCredential", .str "WitnessListCredential"]),
        ("credentialSubject", witnessListSubject seed b n enc)]

/-- 5.2 steps 1-4: generate (5.1, in the offset-`i × b` reading), build, sign. -/
def generateWitnessListCredential (env : Env) (seed : String) (hashes : List Bytes) (b : Nat) :
    Option Json :=
  (generate env seed hashes b).map (fun r =>
    env.sign (unsignedWitnessListCredential r.1 b hashes.length r.2))

/-! ## 5.3 Verify a Credential Witness -/

/-- 5.3 results. -/
inductive Result where
  | valid
  | invalid
  deriving DecidableEq, Repr

/-- 5.3 errors.  Only the first three are named by the text; the others cover inputs the text
does not handle (a missing property, an undecodable or too short `encodedWitnesses`). -/
inductive Error where
  | proofFailed
  | indexOutOfRange
  | notMultibaseU
  | missingProperty
  | undecodable
  | dataTooShort
  deriving DecidableEq, Repr

/-- `DecidableEq` for `Except` (for the checks). -/
instance instDecEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .ok x, .ok y =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .error x, .error y =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

/-- 5.3 steps 1-15.  Inputs: the resolved witness list credential, a credential hash, the
witness index `i`. -/
def verify (env : Env) (wlc : Json) (credentialHash : Bytes) (i : Nat) : Except Error Result :=
  -- step 1
  if !(env.verifyProofs wlc) then .error .proofFailed else
  -- step 2
  match wlc.get? "credentialSubject" with
  | none => .error .missingProperty
  | some subject =>
      -- steps 3-5
      match subject.getStr? "witnessSeed", subject.getInt? "witnessLength",
            subject.getInt? "witnessCount", subject.getStr? "encodedWitnesses" with
      | some seed, some bI, some nI, some encodedWitnesses =>
          let b := bI.toNat
          -- step 6
          if decide ((i : Int) < 1) || decide ((i : Int) > nI) then .error .indexOutOfRange else
          -- steps 7-8
          match encodedWitnesses.toList with
          | 'u' :: rest =>
              -- step 9
              match b64uDecode rest with
              | none => .error .undecodable
              | some data =>
                  let bits := bytesToBits data
                  if bits.length < i * b then .error .dataTooShort else
                  -- step 10
                  let storedW := (bits.drop ((i - 1) * b)).take b
                  -- steps 11-14
                  let computedW := witness env seed credentialHash b
                  -- step 15
                  if storedW = computedW then .ok .valid else .ok .invalid
          | _ => .error .notMultibaseU
      | _, _, _, _ => .error .missingProperty

/-- 7.5: "Verifiers MUST verify the proof on the witness list credential before trusting its
contents": a failing proof always gives an error. -/
theorem verify_proof_first (env : Env) (wlc : Json) (h : Bytes) (i : Nat)
    (hp : env.verifyProofs wlc = false) : verify env wlc h i = .error .proofFailed := by
  simp [verify, hp]

/-- 7.4 "Implementations MUST NOT accept values of b less than 32" and the data-model rules
(2: "Conforming processors MUST produce errors when non-conforming documents are consumed"):
verification preceded by the 4.1 / 4.1.1 checks. -/
def verifyStrict (env : Env) (wlc : Json) (credentialHash : Bytes) (i : Nat) :
    Except Error Result :=
  if !(witnessListCredentialWF wlc) then .error .missingProperty
  else verify env wlc credentialHash i

/-! ### Codec lemmas -/

theorem byteBits_bitsVal (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    byteBits (bitsVal [b0, b1, b2, b3, b4, b5, b6, b7]) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

theorem bitsVal8_lt (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    bitsVal [b0, b1, b2, b3, b4, b5, b6, b7] < 256 := by
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

theorem b64u_six (b0 b1 b2 b3 b4 b5 : Bool) :
    (b64uVal (b64uChar (bitsVal [b0, b1, b2, b3, b4, b5]))).map (natBits 6) =
      some [b0, b1, b2, b3, b4, b5] := by
  revert b0 b1 b2 b3 b4 b5; decide

theorem b64u_short (l : List Bool) (hl : l.length < 6) (hne : l ≠ []) :
    (b64uVal (b64uChar (bitsVal (l ++ List.replicate (6 - l.length) false)))).map (natBits 6) =
      some (l ++ List.replicate (6 - l.length) false) := by
  match l, hl with
  | [a], _ => revert a; decide
  | [a, b], _ => revert a b; decide
  | [a, b, c], _ => revert a b c; decide
  | [a, b, c, d], _ => revert a b c d; decide
  | [a, b, c, d, e], _ => revert a b c d e; decide
  | [], _ => exact absurd rfl hne

/-- No base64url character is the padding character. -/
theorem b64uChar_ne (v : Nat) : b64uChar v ≠ '=' := by
  unfold b64uChar
  rw [List.getD_eq_getElem?_getD]
  cases h : b64uAlphabet[v]? with
  | none => decide
  | some c =>
      have hm : c ∈ b64uAlphabet := List.mem_of_getElem? h
      have hall : ∀ x ∈ b64uAlphabet, x ≠ '=' := by decide
      exact hall c hm

/-- Bits of the base64url text: the original bits followed by zero padding (fewer than 6). -/
theorem b64uBits_encode : ∀ bits : List Bool, ∃ pad : List Bool,
    pad.length < 6 ∧ (∀ x ∈ pad, x = false) ∧ b64uBits (b64uEncodeBits bits) = some (bits ++ pad)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest => by
      obtain ⟨pad, hl, hz, h⟩ := b64uBits_encode rest
      refine ⟨pad, hl, hz, ?_⟩
      have h6 := b64u_six b0 b1 b2 b3 b4 b5
      have hne := b64uChar_ne (bitsVal [b0, b1, b2, b3, b4, b5])
      simp only [b64uEncodeBits]
      generalize b64uChar (bitsVal [b0, b1, b2, b3, b4, b5]) = c at hne h6
      cases hv : b64uVal c with
      | none => rw [hv] at h6; simp at h6
      | some v =>
          rw [hv] at h6
          simp only [Option.map_some, Option.some.injEq] at h6
          unfold b64uBits
          split
          · simp_all
          · simp_all
          · simp_all
          · rename_i c' cs' _ _ heq
            simp only [List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            simp [hv, h, h6]
  | [] => ⟨[], by simp, by simp, rfl⟩
  | [a] => by
      refine ⟨List.replicate 5 false, by simp, by simp, ?_⟩
      revert a; decide
  | [a, b] => by
      refine ⟨List.replicate 4 false, by simp, by simp, ?_⟩
      revert a b; decide
  | [a, b, c] => by
      refine ⟨List.replicate 3 false, by simp, by simp, ?_⟩
      revert a b c; decide
  | [a, b, c, d] => by
      refine ⟨List.replicate 2 false, by simp, by simp, ?_⟩
      revert a b c d; decide
  | [a, b, c, d, e] => by
      refine ⟨List.replicate 1 false, by simp, by simp, ?_⟩
      revert a b c d e; decide

/-- Packing bits into bytes and reading them back gives the bits, when their number is a
multiple of 8. -/
theorem bytesToBits_bitsToBytes : ∀ (bits : List Bool), bits.length % 8 = 0 →
    bytesToBits (bitsToBytes bits) = bits
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, h => by
      have h' : rest.length % 8 = 0 := by simp at h; omega
      simp only [bitsToBytes, bytesToBits, List.flatMap_cons]
      rw [byteBits_bitsVal]
      have := bytesToBits_bitsToBytes rest h'
      simp only [bytesToBits] at this
      rw [this]; rfl
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h

theorem bit_ite (n : Nat) : (if (n % 2 == 1) = true then 1 else 0) = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- A byte read as bits and back. -/
theorem bitsVal_byteBits (b : Nat) (hb : b < 256) : bitsVal (byteBits b) = b := by
  have key : ∀ v : Fin 256, bitsVal (byteBits v.val) = v.val := by decide +kernel
  exact key ⟨b, hb⟩

/-- Reading bytes as bits and packing them again gives the bytes back (bytes below 256), even
with fewer than 8 extra bits at the end. -/
theorem bitsToBytes_bytesToBits : ∀ (bs : Bytes) (pad : List Bool), (∀ b ∈ bs, b < 256) →
    pad.length < 8 → bitsToBytes (bytesToBits bs ++ pad) = bs
  | [], pad, _, hp => by
      match pad, hp with
      | [], _ => rfl
      | [_], _ => rfl
      | [_, _], _ => rfl
      | [_, _, _], _ => rfl
      | [_, _, _, _], _ => rfl
      | [_, _, _, _, _], _ => rfl
      | [_, _, _, _, _, _], _ => rfl
      | [_, _, _, _, _, _, _], _ => rfl
  | b :: bs, pad, h, hp => by
      have hb : b < 256 := h b (by simp)
      have hbs : ∀ x ∈ bs, x < 256 := fun x hx => h x (by simp [hx])
      have kb := bitsVal_byteBits b hb
      simp only [bytesToBits, List.flatMap_cons] at *
      simp only [byteBits, List.cons_append, List.nil_append] at *
      simp only [bitsToBytes]
      have kb' : bitsVal [b / 128 % 2 == 1, b / 64 % 2 == 1, b / 32 % 2 == 1, b / 16 % 2 == 1,
          b / 8 % 2 == 1, b / 4 % 2 == 1, b / 2 % 2 == 1, b % 2 == 1] = b := kb
      rw [kb']
      have ih := bitsToBytes_bytesToBits bs pad hbs hp
      simp only [bytesToBits] at ih
      rw [ih]

/-- Every packed byte is below 256. -/
theorem bitsToBytes_lt : ∀ (bits : List Bool), ∀ b ∈ bitsToBytes bits, b < 256
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => by
      intro b hb
      simp only [bitsToBytes, List.mem_cons] at hb
      rcases hb with e | e
      · rw [e]; exact bitsVal8_lt _ _ _ _ _ _ _ _
      · exact bitsToBytes_lt rest b e
  | [] => by simp [bitsToBytes]
  | [_] => by simp [bitsToBytes]
  | [_, _] => by simp [bitsToBytes]
  | [_, _, _] => by simp [bitsToBytes]
  | [_, _, _, _] => by simp [bitsToBytes]
  | [_, _, _, _, _] => by simp [bitsToBytes]
  | [_, _, _, _, _, _] => by simp [bitsToBytes]
  | [_, _, _, _, _, _, _] => by simp [bitsToBytes]

/-- base64url decoding inverts encoding on bytes. -/
theorem b64uDecode_b64uEncode (bs : Bytes) (h : ∀ b ∈ bs, b < 256) :
    b64uDecode (b64uEncode bs) = some bs := by
  obtain ⟨pad, hl, _, hb⟩ := b64uBits_encode (bytesToBits bs)
  simp only [b64uDecode, b64uEncode, hb, Option.map_some]
  rw [bitsToBytes_bytesToBits bs pad h (by omega)]

/-- The decoded bits of `encodeData data` are `padTo8 data`. -/
theorem decode_encodeData (data : List Bool) :
    ((mbB64uDecode (encodeData data)).map bytesToBits) = some (padTo8 data) := by
  have h8 : (padTo8 data).length % 8 = 0 := by
    simp only [padTo8, List.length_append, List.length_replicate]; omega
  simp only [encodeData, mbB64uEncode, mbB64uDecode, String.toList_ofList]
  rw [b64uDecode_b64uEncode _ (bitsToBytes_lt _)]
  simp [bytesToBits_bitsToBytes _ h8]

/-- Bits `k × b ... (k + 1) × b − 1` of a concatenation of `b`-bit blocks are block `k`. -/
theorem extract_block : ∀ (ws : List (List Bool)) (b k : Nat) (tail : List Bool),
    (∀ w ∈ ws, w.length = b) → (hk : k < ws.length) →
    (((ws.flatMap id) ++ tail).drop (k * b)).take b = ws[k]
  | [], _, _, _, _, hk => absurd hk (by simp)
  | w :: ws, b, 0, tail, h, _ => by
      have hw : w.length = b := h w (by simp)
      simp [List.flatMap_cons, List.append_assoc, ← hw]
  | w :: ws, b, k + 1, tail, h, hk => by
      have hw : w.length = b := h w (by simp)
      have ih := extract_block ws b k tail (fun x hx => h x (by simp [hx])) (by simp at hk; omega)
      simp only [List.flatMap_cons, id, List.append_assoc, List.getElem_cons_succ]
      rw [show (k + 1) * b = w.length + k * b by rw [hw, Nat.succ_mul, Nat.add_comm]]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih

/-! ### Round trip: what Generate writes, Verify accepts -/

theorem sum_map_const_nat (b : Nat) : ∀ l : List Bytes, (l.map (fun _ => b)).sum = b * l.length
  | [] => by simp
  | _ :: l => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const_nat b l]
      rw [Nat.mul_succ]; omega

theorem encodeData_toList (d : List Bool) :
    (encodeData d).toList = 'u' :: b64uEncode (bitsToBytes (padTo8 d)) := by
  simp [encodeData, mbB64uEncode]

/-- Main theorem for 5.1 / 5.3: for a witness list built by `generate` (offset `i × b`) and any
signed credential carrying it whose proofs verify, Verify a Credential Witness returns valid
for the hash at every position `k` with witness index `k + 1` (SHA-256 output: 32 bytes;
`b ≤ 256`). -/
theorem verify_generate (env : Env) (hH : ∀ m, (env.hash m).length = 32)
    (seed : String) (hs : List Bytes) (b : Nat) (hb : b ≤ 256) (wlc : Json)
    (hproof : env.verifyProofs wlc = true)
    (hsub : wlc.get? "credentialSubject" =
      some (witnessListSubject seed b hs.length
        (encodeData (hs.flatMap (fun m => witness env seed m b)))))
    (k : Nat) (hk : k < hs.length) :
    verify env wlc hs[k] (k + 1) = .ok .valid := by
  let data := hs.flatMap (fun m => witness env seed m b)
  have hdl : data.length = hs.length * b := by
    simp only [data, List.length_flatMap]
    rw [List.map_congr_left (fun m _ => witness_length env hH seed m b hb), sum_map_const_nat]
    exact Nat.mul_comm _ _
  have hdec : b64uDecode (b64uEncode (bitsToBytes (padTo8 data))) =
      some (bitsToBytes (padTo8 data)) := b64uDecode_b64uEncode _ (bitsToBytes_lt _)
  have h8 : (padTo8 data).length % 8 = 0 := by
    simp only [padTo8, List.length_append, List.length_replicate]; omega
  have hbits : bytesToBits (bitsToBytes (padTo8 data)) = padTo8 data :=
    bytesToBits_bitsToBytes _ h8
  have hplen : data.length ≤ (padTo8 data).length := by simp [padTo8]
  have hws : ∀ w ∈ hs.map (fun m => witness env seed m b), w.length = b := by
    intro w hw
    simp only [List.mem_map] at hw
    obtain ⟨m, _, rfl⟩ := hw
    exact witness_length env hH seed m b hb
  have hflat : data = (hs.map (fun m => witness env seed m b)).flatMap id := by
    simp [data, List.flatMap_map]
  have hext : ((padTo8 data).drop (k * b)).take b = witness env seed hs[k] b := by
    have e := extract_block (hs.map (fun m => witness env seed m b)) b k
      (List.replicate ((8 - data.length % 8) % 8) false) hws (by simpa using hk)
    rw [← hflat] at e
    simpa [padTo8] using e
  unfold verify
  rw [hproof, hsub]
  have hi1 : ¬ ((((k + 1 : Nat)) : Int) < 1) := by omega
  have hi2 : ¬ ((((k + 1 : Nat)) : Int) > ((hs.length : Nat) : Int)) := by omega
  have hlen : ¬ ((padTo8 data).length < (k + 1) * b) := by
    have : (k + 1) * b ≤ hs.length * b := Nat.mul_le_mul_right _ hk
    omega
  simp only [witnessListSubject, Json.getStr?, Json.getInt?, Json.get?, List.find?_cons,
    String.reduceBEq, Bool.false_eq_true, Option.map_some, Option.bind_some, Json.asStr?,
    Json.asInt?, Bool.not_true, ite_false, Int.toNat_natCast,
    decide_eq_false hi1, decide_eq_false hi2, Bool.or_false]
  rw [show (encodeData (List.flatMap (fun m => witness env seed m b) hs)) = encodeData data from rfl]
  simp only [encodeData_toList, hdec, hbits, hlen, ite_false, Nat.add_sub_cancel, hext, ite_true]

/-! ## 6 Usage Modes -/

/-- Delegated: dereferencing URLs and (implicit mode) the issuer's discovery mechanism. -/
structure ModeEnv where
  /-- Dereference a URL to a credential. -/
  deref : String → Option Json
  /-- 6.1: "a discovery mechanism ... that maps a given status list URL to the corresponding
  witness list credential URL". -/
  discover : String → Option String

/-- Errors of the mode algorithms (the steps name none; added for missing pieces). -/
inductive ModeError where
  | noEntry
  | badIndex
  | discoveryFailed
  | derefFailed
  | witness (e : Error)
  deriving DecidableEq, Repr

/-- The credentialStatus entries of a credential (one value or an array). -/
def statusEntries (vc : Json) : List Json :=
  match vc.get? "credentialStatus" with
  | some v => v.oneOrMany
  | none => []

/-- Decimal digits of a string (statusListIndex is a string in Bitstring Status List). -/
def parseNatStr (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => cs.foldlM (fun acc c => if '0' ≤ c ∧ c ≤ '9' then some (acc * 10 + (c.toNat - 48))
                                  else none) 0

/-- Lift a witness verification result. -/
def liftW : Except Error Result → Except ModeError Result
  | .ok r => .ok r
  | .error e => .error (.witness e)

/-- 6.1 Implicit Mode: "The verifier locates the witness list using out-of-band information —
typically derived from the credential's existing credentialStatus entry — and reuses the status
list index as the witness index." -/
def verifyImplicit (env : Env) (m : ModeEnv) (vc : Json) (credentialHash : Bytes) :
    Except ModeError Result :=
  match (statusEntries vc).find? (fun e => e.hasType "BitstringStatusListEntry") with
  | none => .error .noEntry
  | some e =>
      match e.getStr? "statusListCredential", (e.getStr? "statusListIndex").bind parseNatStr with
      | some url, some idx =>
          match m.discover url with
          | none => .error .discoveryFailed
          | some wurl =>
              match m.deref wurl with
              | none => .error .derefFailed
              | some wlc => liftW (verify env wlc credentialHash idx)
      | _, _ => .error .badIndex

/-- 6.1 "This mode REQUIRES that": the status entry's index corresponds 1:1 to a position in the
witness list (here: the index is a valid witness index of the discovered list), and the issuer
publishes a discovery mechanism (it resolves the entry's URL). -/
def ImplicitRequirements (m : ModeEnv) (vc : Json) : Prop :=
  ∃ e ∈ statusEntries vc, e.hasType "BitstringStatusListEntry" = true ∧
    ∃ url idx wurl wlc, e.getStr? "statusListCredential" = some url ∧
      (e.getStr? "statusListIndex").bind parseNatStr = some idx ∧
      m.discover url = some wurl ∧ m.deref wurl = some wlc ∧
      ∃ n, (wlc.get? "credentialSubject").bind (fun s => s.getInt? "witnessCount") = some n ∧
        1 ≤ (idx : Int) ∧ (idx : Int) ≤ n

/-- 6.2.1 Verification in Explicit Mode, steps 1-4. -/
def verifyExplicit (env : Env) (m : ModeEnv) (vc : Json) (credentialHash : Bytes) :
    Except ModeError Result :=
  -- step 1
  match (statusEntries vc).find? (fun e => e.hasType "WitnessListEntry") with
  | none => .error .noEntry
  | some e =>
      -- step 2
      match e.getStr? "witnessListCredential", e.getInt? "witnessIndex" with
      | some url, some i =>
          -- step 3
          match m.deref url with
          | none => .error .derefFailed
          -- step 4
          | some wlc => liftW (verify env wlc credentialHash i.toNat)
      | _, _ => .error .badIndex

/-- 6.3 Standalone Mode: "The allocation of witness indices to credentials is defined by the
specific application"; verification is 5.3 with the application's index. -/
def verifyStandalone (env : Env) (wlc : Json) (credentialHash : Bytes) (i : Nat) :
    Except Error Result := verify env wlc credentialHash i

/-! ## 9 JSON-LD Context -/

/-- 9 / Example 4: the terms of the v1rc1 context and their IRIs. -/
def contextTerms : List (String × String) :=
  [("WitnessListCredential", "https://w3id.org/vc-forgery-defense#WitnessListCredential"),
   ("WitnessList", "https://w3id.org/vc-forgery-defense#WitnessList"),
   ("WitnessListEntry", "https://w3id.org/vc-forgery-defense#WitnessListEntry"),
   ("witnessSeed", "https://w3id.org/vc-forgery-defense#witnessSeed"),
   ("encodedWitnesses", "https://w3id.org/vc-forgery-defense#encodedWitnesses"),
   ("witnessLength", "https://w3id.org/vc-forgery-defense#witnessLength"),
   ("witnessCount", "https://w3id.org/vc-forgery-defense#witnessCount"),
   ("witnessIndex", "https://w3id.org/vc-forgery-defense#witnessIndex"),
   ("witnessListCredential", "https://w3id.org/vc-forgery-defense#witnessListCredential")]

/-- The value types the context gives (term, `@type`). -/
def contextTypes : List (String × String) :=
  [("encodedWitnesses", "https://w3id.org/security#multibase"),
   ("witnessLength", "http://www.w3.org/2001/XMLSchema#integer"),
   ("witnessCount", "http://www.w3.org/2001/XMLSchema#integer"),
   ("witnessIndex", "http://www.w3.org/2001/XMLSchema#integer"),
   ("witnessListCredential", "@id")]

/-- The IRI a context object gives a term (a string value or the `@id` of an object value). -/
def termIri (ctx : Json) (t : String) : Option String :=
  match (ctx.get? "@context").bind (fun c => c.get? t) with
  | some (.str s) => some s
  | some v => v.getStr? "@id"
  | none => none

/-- The `@type` a context object gives a term. -/
def termType (ctx : Json) (t : String) : Option String :=
  ((ctx.get? "@context").bind (fun c => c.get? t)).bind (fun v => v.getStr? "@type")


/-! ## Deployment requirements (4.1, 7.2, 7.3, 7.6, 7.7, 7.8, 8.2)

These requirements are addressed to issuers, verifiers and relying parties.  They are stated as
predicates on the documents and on a record of how a witness list credential is published. -/

/-- The `verificationMethod` values of the proof(s) of a credential (`proof` is one object or an
array of objects). -/
def proofMethods (vc : Json) : List String :=
  match vc.get? "proof" with
  | none => []
  | some p => (p.oneOrMany).filterMap (fun q => q.getStr? "verificationMethod")

/-- 4.1: "Issuers SHOULD use a separate key pair ... to sign the witness list credential": no key
that signs the witness list credential signs one of the credentials it covers. -/
def SeparateKeyPair (wlc : Json) (covered : List Json) : Prop :=
  ∀ m ∈ proofMethods wlc, ∀ vc ∈ covered, m ∉ proofMethods vc

/-- How a witness list credential is distributed (4.1, 7.2, 7.7, 8.2). -/
structure Publication where
  /-- distributed via a space-constrained medium (4.1) -/
  spaceConstrained : Bool
  /-- CBOR-LD encoded and transmitted as bytes (4.1) -/
  cborld : Bool
  /-- published over an integrity-protected channel (7.7) -/
  integrityProtected : Bool
  /-- served through a CDN or a content-addressed system (8.2) -/
  viaCdnOrContentAddressed : Bool
  /-- the parties to which the list is distributed (7.2) -/
  recipients : List String

/-- 4.1: "When WitnessListCredentials are distributed ... via a space-constrained medium ... it is
RECOMMENDED that they are CBOR-LD encoded and transmitted as bytes". -/
def CborLdRecommended (p : Publication) : Prop := p.spaceConstrained = true → p.cborld = true

/-- 7.2: "Issuers who wish to restrict verification to a specific set of verifiers SHOULD limit
distribution of the witness list credential accordingly". -/
def LimitedDistribution (restrictTo : Option (List String)) (p : Publication) : Prop :=
  match restrictTo with
  | none => True
  | some vs => ∀ r ∈ p.recipients, r ∈ vs

/-- 7.7: "Issuers MUST publish witness list credentials over integrity-protected channels". -/
def IntegrityProtectedPublication (p : Publication) : Prop := p.integrityProtected = true

/-- 8.2: "Issuers SHOULD serve witness lists through CDNs or content-addressed systems". -/
def ServedViaCdn (p : Publication) : Prop := p.viaCdnOrContentAddressed = true

/-- 7.8: "Relying parties that require evidence of issuance to survive later repudiation SHOULD
retain (cache or archive) the witness list credentials they relied upon, together with their
proofs and validity periods": every list relied upon is retained, whole (so with its `proof`
and `validFrom` / `validUntil` members). -/
def RetainsEvidence (requiresEvidence : Bool) (relied retained : List Json) : Prop :=
  requiresEvidence = true → ∀ w ∈ relied, w ∈ retained

/-- 8.2 / 7.5: "Verifiers SHOULD cache witness list credentials": a credential fetched once for a
validity period is not fetched again within it (`fetches` lists the times of the fetches, `from`
and `until` the validity period). -/
def CachesWithinValidity (fetches : List Nat) (from_ until_ : Nat) : Prop :=
  ∀ t ∈ fetches, from_ ≤ t → t ≤ until_ → (fetches.filter (fun u => from_ ≤ u ∧ u ≤ until_)).length ≤ 1

/-- 7.6: "issuers SHOULD use fixed witnessCount values, such that across all witness lists the total
number of witnesses does not change": at every moment (a snapshot is the list of the witness
list credentials published then) the sum of the `witnessCount` values is the same. -/
def FixedWitnessTotal (snapshots : List (List Json)) : Prop :=
  ∀ a ∈ snapshots, ∀ b ∈ snapshots,
    (a.map (fun w => ((w.get? "credentialSubject").bind (fun s => s.getInt? "witnessCount")).getD 0)).sum
    = (b.map (fun w => ((w.get? "credentialSubject").bind (fun s => s.getInt? "witnessCount")).getD 0)).sum

/-- 7.3 / 3: "Seeds therefore need to carry at least 122 bits of min-entropy": a seed generator is
given by the weights of its possible outputs; min-entropy is `−log2` of the largest probability, so
at least `k` bits means every weight is at most `total / 2^k`. -/
def MinEntropyAtLeast (weights : List (String × Nat)) (k : Nat) : Prop :=
  ∀ p ∈ weights, p.2 * 2 ^ k ≤ (weights.map (·.2)).sum

/-- 4.1.1 / 7.3: the seed of a list is generated with at least 122 bits of min-entropy. -/
def SeedEntropyOk (weights : List (String × Nat)) : Prop := MinEntropyAtLeast weights 122

/-- 7.4: "A minimum of 64 is RECOMMENDED for credentials of significant value" (what is
"significant" is not defined; it is an input). -/
def MinimumSixtyFourRecommended (significant : Bool) (wlc : Json) : Prop :=
  significant = true →
    match (wlc.get? "credentialSubject").bind (fun s => s.getInt? "witnessLength") with
    | some b => 64 ≤ b
    | none => False

/-- 7.1: "Issuers SHOULD sign the witness list credential with a post-quantum signature scheme
whenever the credentials it covers are of significant value or long validity" (`isPq` stands for
the classification of cryptosuites, which the document does not give). -/
def PostQuantumRecommended (isPq : String → Bool) (significantOrLong : Bool) (wlc : Json) : Prop :=
  significantOrLong = true →
    ∀ p ∈ (wlc.get? "proof").map Json.oneOrMany |>.getD [], isPq ((p.getStr? "cryptosuite").getD "") = true

end Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Forgery
