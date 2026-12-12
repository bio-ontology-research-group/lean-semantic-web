import Owl2Verify.SemWeb.Full.VcExtras.StatusList
/-!
  Owl2Verify.SemWeb.Full.VcExtras.StatusListChecks

  Bitstring Status List v1.0: validation of the translation against the document's examples
  and its own statements, the general round-trip theorem (Generate, then Validate, reads back
  the status written), and the two places where the algorithms do not fit together
  (Observations 1 and 2 in the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.VcExtras.StatusList

open Owl2Verify.SemWeb.Full.VcExtras

/-! ## Example 1 (section 2.1): two simple entries -/

/-- Example 1, first `credentialStatus` entry. -/
def ex1Entry1 : Json := .obj
  [("id", .str "https://example.com/credentials/status/3#94567"),
   ("type", .str "BitstringStatusListEntry"),
   ("statusPurpose", .str "revocation"),
   ("statusListIndex", .str "94567"),
   ("statusListCredential", .str "https://example.com/credentials/status/3")]

/-- Example 1, second entry. -/
def ex1Entry2 : Json := .obj
  [("id", .str "https://example.com/credentials/status/4#23452"),
   ("type", .str "BitstringStatusListEntry"),
   ("statusPurpose", .str "suspension"),
   ("statusListIndex", .str "23452"),
   ("statusListCredential", .str "https://example.com/credentials/status/4")]

/-- Example 1, the credential. -/
def ex1 : Json := .obj
  [("@context", .arr [.str "https://www.w3.org/ns/credentials/v2",
                      .str "https://www.w3.org/ns/credentials/examples/v2"]),
   ("id", .str "https://example.com/credentials/23894672394"),
   ("type", .arr [.str "VerifiableCredential", .str "EmployeeIdCredential"]),
   ("issuer", .str "did:example:12345"),
   ("validFrom", .str "2024-04-05T14:27:42Z"),
   ("credentialStatus", .arr [ex1Entry1, ex1Entry2]),
   ("credentialSubject", .obj [("id", .str "did:example:6789"), ("type", .str "Person"),
      ("employeeId", .str "A-123456")])]

/-- A URL test good enough for the examples (`https:` or `did:` scheme). -/
def exIsUrl (s : String) : Bool := startsWithS s "https://" || startsWithS s "did:"

example : parseEntry exIsUrl ex1Entry1 = .ok
    { id := some "https://example.com/credentials/status/3#94567",
      statusPurpose := "revocation", statusListIndex := 94567,
      statusListCredential := "https://example.com/credentials/status/3",
      statusSize := none, statusMessage := none, statusReference := none } := by decide

example : parseEntry exIsUrl ex1Entry2 = .ok
    { id := some "https://example.com/credentials/status/4#23452",
      statusPurpose := "suspension", statusListIndex := 23452,
      statusListCredential := "https://example.com/credentials/status/4",
      statusSize := none, statusMessage := none, statusReference := none } := by decide

/-- Without `statusSize` the size is processed as 1 (2.1). -/
example : ((parseEntry exIsUrl ex1Entry1).toOption.map Entry.size) = some 1 := by decide

example : (credentialStatusEntries ex1).length = 2 := by decide

/-! ## Example 2 (section 2.1): a `message` entry with `statusSize` 2 -/

/-- Example 2's entry, with the three `statusMessage` elements the document shows (it elides
the rest with "..."). -/
def ex2EntryShown : Json := .obj
  [("id", .str "https://example.com/credentials/status/8#492847"),
   ("type", .str "BitstringStatusListEntry"),
   ("statusPurpose", .str "message"),
   ("statusListIndex", .str "492847"),
   ("statusSize", .num 2),
   ("statusListCredential", .str "https://example.com/credentials/status/8"),
   ("statusMessage", .arr
      [.obj [("status", .str "0x0"), ("message", .str "pending_review")],
       .obj [("status", .str "0x1"), ("message", .str "accepted")],
       .obj [("status", .str "0x2"), ("message", .str "rejected")]]),
   ("statusReference", .str "https://example.org/status-dictionary/")]

/-- "statusMessage array MUST have ... 4 elements if statusSize has 2 bits": the three shown
elements alone are rejected. -/
example : parseEntry exIsUrl ex2EntryShown = .error .MALFORMED_VALUE_ERROR := by decide

/-- Example 2 completed with a fourth element (`0x3`, our own message text). -/
def ex2Entry : Json := .obj
  [("id", .str "https://example.com/credentials/status/8#492847"),
   ("type", .str "BitstringStatusListEntry"),
   ("statusPurpose", .str "message"),
   ("statusListIndex", .str "492847"),
   ("statusSize", .num 2),
   ("statusListCredential", .str "https://example.com/credentials/status/8"),
   ("statusMessage", .arr
      [.obj [("status", .str "0x0"), ("message", .str "pending_review")],
       .obj [("status", .str "0x1"), ("message", .str "accepted")],
       .obj [("status", .str "0x2"), ("message", .str "rejected")],
       .obj [("status", .str "0x3"), ("message", .str "undefined")]]),
   ("statusReference", .str "https://example.org/status-dictionary/")]

example : ((parseEntry exIsUrl ex2Entry).toOption.map fun e =>
    (e.size, e.statusListIndex, (e.statusMessage.getD []).map StatusMessage.status,
      e.statusReference)) =
    some (2, 492847, [0, 1, 2, 3], some ["https://example.org/status-dictionary/"]) := by
  decide

/-- statusSize 2 without `statusMessage` is rejected ("MUST be present if statusSize is greater
than 1"). -/
example : parseEntry exIsUrl (ex2Entry.erase "statusMessage") = .error .MALFORMED_VALUE_ERROR := by
  decide

/-- `statusSize` 0 is rejected ("MUST be an integer greater than zero"). -/
example : parseEntry exIsUrl (ex1Entry1.set "statusSize" (.num 0)) = .error .MALFORMED_VALUE_ERROR := by
  decide

/-- An `id` equal to the status list URL is rejected ("It MUST NOT be the URL for the status
list"). -/
example : parseEntry exIsUrl (ex1Entry1.set "id" (.str "https://example.com/credentials/status/3"))
    = .error .MALFORMED_VALUE_ERROR := by decide

/-- A negative or non-decimal `statusListIndex` is rejected. -/
example : parseEntry exIsUrl (ex1Entry1.set "statusListIndex" (.str "-1"))
    = .error .MALFORMED_VALUE_ERROR := by decide
example : parseEntry exIsUrl (ex1Entry1.set "statusListIndex" (.num 94567))
    = .error .MALFORMED_VALUE_ERROR := by decide

/-! ## Example 3 (section 2.2): the status list credential -/

/-- Example 3's `encodedList`. -/
def ex3EncodedList : String := "uH4sIAAAAAAAAA-3BMQEAAADCoPVPbQwfoAAAAAAAAAAAAAAAAAAAAIC3AYbSVKsAQAAA"

/-- Example 3. -/
def ex3 : Json := .obj
  [("@context", .arr [.str "https://www.w3.org/ns/credentials/v2"]),
   ("id", .str "https://example.com/credentials/status/3"),
   ("type", .arr [.str "VerifiableCredential", .str "BitstringStatusListCredential"]),
   ("issuer", .str "did:example:12345"),
   ("validFrom", .str "2021-04-05T14:27:40Z"),
   ("credentialSubject", .obj
      [("id", .str "https://example.com/status/3#list"),
       ("type", .str "BitstringStatusList"),
       ("statusPurpose", .str "revocation"),
       ("encodedList", .str ex3EncodedList)])]

example : parseListCredential ex3 = .ok
    { id := some "https://example.com/credentials/status/3",
      types := ["VerifiableCredential", "BitstringStatusListCredential"],
      validFrom := some "2021-04-05T14:27:40Z", validUntil := none,
      statusPurposes := ["revocation"], encodedList := ex3EncodedList, ttl := none,
      statusSize := none, statusMessages := none } := by decide

/-- The `id` of Example 3 matches the `statusListCredential` of Example 1's first entry (2.2:
"MAY express an id property that matches the value specified in statusListCredential"). -/
example : ex3.getStr? "id" = ex1Entry1.getStr? "statusListCredential" := by decide

/-- Example 3's `encodedList` is Multibase base64url: it decodes to 51 bytes that form a GZIP
member (ID1 31, ID2 139, CM 8) whose ISIZE is 16384, i.e. the uncompressed bitstring is
16384 bytes = 131072 bits, the 16KB minimum of 2.2. -/
example : (mbDecodeRef ex3EncodedList).map List.length = some 51 := by decide +kernel
example : (mbDecodeRef ex3EncodedList).map gzipHeaderOk = some true := by decide +kernel
example : (mbDecodeRef ex3EncodedList).bind gzipISize = some 16384 := by decide +kernel
example : 16384 * 8 = 131072 := by decide

/-- A `message` purpose without `statusMessages` / `statusSize` in the subject is rejected
(2.2). -/
example : parseListCredential (ex3.set "credentialSubject"
    (.obj [("type", .str "BitstringStatusList"), ("statusPurpose", .str "message"),
           ("encodedList", .str ex3EncodedList)])) = .error .MALFORMED_VALUE_ERROR := by decide

/-- A list credential whose `type` lacks BitstringStatusListCredential is rejected (2.2). -/
example : parseListCredential (ex3.set "type" (.arr [.str "VerifiableCredential"]))
    = .error .MALFORMED_VALUE_ERROR := by decide

/-! ## Bit layout (2.2, 7.1) -/

/-- "the first index, with a value of zero (0), is located at the left-most bit". -/
example : unpack [128] = [true, false, false, false, false, false, false, false] := by decide
/-- The last index of a two-byte bitstring is 15, the right-most bit of the last byte. -/
example : (unpack [0, 1]).length - 1 = 15 ∧ (unpack [0, 1])[15]? = some true := by decide
/-- 7.1: "if a bitstring is 131,072 bits in size (16KB), the first index will be 0, and the last
index will be 131,071". -/
example : 16384 * 8 - 1 = 131071 := by decide
/-- A 2-bit entry at index 3 reads bits 6 and 7 of the first byte. -/
example : readBits (unpack [0b00000010]) (3 * 2) 2 = 2 := by decide

/-! ## Algorithms on a small list (with an identity codec in place of GZIP) -/

/-- An identity codec standing in for GZIP in the small tests (not GZIP: GZIP is a parameter
of the translation; this instance only shows the round-trip law can be met). -/
def idGzip : Gzip where
  compress := fun b => b.map (· % 256)
  decompress := fun b => some b
  compress_bytes := by
    intro b x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact Nat.mod_lt _ (by decide)
  decompress_compress := by
    intro b hb
    simp only [Option.some.injEq]
    conv => rhs; rw [← List.map_id b]
    apply List.map_congr_left
    intro x hx
    exact Nat.mod_eq_of_lt (hb x hx)

/-- A list of 16 bits (2 bytes) with credential 5 revoked (size 1) and credential 2 suspended. -/
def smallIssued : List Issued := [⟨5, 1, 1⟩, ⟨2, 1, 1⟩, ⟨9, 1, 0⟩]

example : generationBits 16 smallIssued =
    [false, false, true, false, false, true, false, false,
     false, false, false, false, false, false, false, false] := by decide

example : pack (generationBits 16 smallIssued) = [0b00100100, 0] := by decide

/-- The compressed bitstring with the reference Multibase and the identity codec. -/
example : bitstringGeneration mbRef idGzip 16 smallIssued = "uJAA" := by decide

/-- A status list credential produced by Generate (proof generation: identity). -/
def smallList : Json :=
  generate { mb := mbRef, gz := idGzip, prove := id } 16
    (.obj [("id", .str "https://example.com/status/7"),
           ("type", .arr [.str "VerifiableCredential", .str "BitstringStatusListCredential"]),
           ("credentialSubject", .obj [("type", .str "BitstringStatusList"),
                                       ("statusPurpose", .str "revocation")])])
    smallIssued

/-- The test environment: dereferencing returns `smallList`; proofs verify. -/
def smallEnv (proofsOk : Bool) : Env where
  mb := mbRef
  gz := idGzip
  dereference := fun u => if u = "https://example.com/status/7" then some smallList else none
  proofsVerify := fun _ => proofsOk
  isUrl := exIsUrl

/-- A credential with a revocation entry at index `i`. -/
def credAt (i : String) (purpose : String := "revocation")
    (list : String := "https://example.com/status/7") : Json := .obj
  [("credentialStatus", .obj
     [("type", .str "BitstringStatusListEntry"), ("statusPurpose", .str purpose),
      ("statusListIndex", .str i), ("statusListCredential", .str list)])]

/-- Index 5 is revoked: status 1, not valid. -/
example : validate (smallEnv true) 16 (credAt "5") 0 =
    .ok { status := 1, purpose := "revocation", valid := false, message := none } := by decide
/-- Index 4 is not: status 0, valid. -/
example : validate (smallEnv true) 16 (credAt "4") 0 =
    .ok { status := 0, purpose := "revocation", valid := true, message := none } := by decide
/-- Step 4: failed dereference. -/
example : validate (smallEnv true) 16 (credAt "4" "revocation" "https://example.com/none") 0 =
    .error .STATUS_RETRIEVAL_ERROR := by decide
/-- Step 4: failed proof verification. -/
example : validate (smallEnv false) 16 (credAt "4") 0 = .error .STATUS_VERIFICATION_ERROR := by
  decide
/-- Step 5: purpose mismatch. -/
example : validate (smallEnv true) 16 (credAt "4" "suspension") 0 =
    .error .STATUS_VERIFICATION_ERROR := by decide
/-- Step 9: list shorter than the minimum number of entries. -/
example : validate (smallEnv true) 131072 (credAt "4") 0 = .error .STATUS_LIST_LENGTH_ERROR := by
  decide
/-- Step 10: index outside the bitstring. -/
example : validate (smallEnv true) 16 (credAt "16") 0 = .error .RANGE_ERROR := by decide

/-! ## General theorems -/

/-- Conformance (1.3): "Conforming processors MUST produce errors when non-conforming documents
are consumed": an entry that does not conform makes Validate fail. -/
theorem validate_rejects_malformed_entry (env : Env) (m : Nat) (cred : Json) (pos : Nat)
    (j : Json) (hj : (credentialStatusEntries cred)[pos]? = some j)
    (hbad : ∀ e, parseEntry env.isUrl j ≠ .ok e) :
    ∃ c, validate env m cred pos = .error c := by
  unfold validate
  rw [hj]
  cases h : parseEntry env.isUrl j with
  | error c => exact ⟨c, by simp [h, bind, Except.bind, pure, Except.pure]⟩
  | ok e => exact absurd h (hbad e)

/-- Writing a list of credentials whose ranges avoid `[p, p+w)` leaves those bits alone. -/
theorem readBits_setStatuses_disjoint (bits : List Bool) (xs : List Issued) (p w : Nat)
    (h : ∀ d ∈ xs, p + w ≤ d.index * d.size ∨ d.index * d.size + d.size ≤ p) :
    readBits (setStatuses bits xs) p w = readBits bits p w := by
  unfold setStatuses
  induction xs generalizing bits with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun d' hd' => h d' (by simp [hd'])), readBits_writeBits_disjoint _ _ _ _ _ _
        (h d (by simp))]

/-- Generation then reading: in a list made by the Bitstring Generation Algorithm, the entry of
an issued credential `c` holds `c.status` (modulo 2^size), provided no later credential's
entry overlaps it. -/
theorem read_generated (minBits : Nat) (xs ys : List Issued) (c : Issued)
    (hys : ∀ d ∈ ys, c.index * c.size + c.size ≤ d.index * d.size ∨
      d.index * d.size + d.size ≤ c.index * c.size) :
    readBits (generationBits minBits (xs ++ c :: ys)) (c.index * c.size) c.size
      = c.status % 2 ^ c.size := by
  unfold generationBits
  have hfit : c.index * c.size + c.size ≤
      (setStatuses (initialBitstring minBits (xs ++ c :: ys)) xs).length := by
    rw [length_setStatuses]
    simp only [initialBitstring, List.length_replicate]
    have h1 : c.index * c.size + c.size ≤ neededBits (xs ++ c :: ys) := by
      unfold neededBits
      rw [List.foldl_append, List.foldl_cons]
      have key : ∀ (l : List Issued) (m : Nat),
          m ≤ l.foldl (fun m c => max m (c.index * c.size + c.size)) m := by
        intro l; induction l with
        | nil => intro m; exact Nat.le_refl _
        | cons a as ih => intro m; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
      exact Nat.le_trans (Nat.le_max_right _ _) (key ys _)
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right _ _) (le_roundUp8 _))
  unfold setStatuses
  rw [List.foldl_append, List.foldl_cons]
  have := readBits_setStatuses_disjoint
    (writeBits (setStatuses (initialBitstring minBits (xs ++ c :: ys)) xs)
      (c.index * c.size) c.size c.status) ys _ _ hys
  unfold setStatuses at this
  rw [this]
  unfold setStatuses at hfit
  exact readBits_writeBits _ _ _ _ hfit

/-- Round trip through the Validate algorithm (steps 6-15): for a status list whose
`encodedList` was produced by the Bitstring Generation Algorithm, validating an entry that
names credential `c`'s index and size returns `c`'s status, and `valid` is true exactly when
that status is 0 — whenever the list is long enough (step 9) and no later credential
overlaps. -/
theorem validateCore_generated (env : Env) (minE minBits : Nat) (e : Entry) (l : ListCredential)
    (xs ys : List Issued) (c : Issued)
    (hl : l.encodedList = bitstringGeneration env.mb env.gz minBits (xs ++ c :: ys))
    (hi : e.statusListIndex = c.index) (hs : e.size = c.size)
    (hys : ∀ d ∈ ys, c.index * c.size + c.size ≤ d.index * d.size ∨
      d.index * d.size + d.size ≤ c.index * c.size)
    (hmin : (generationBits minBits (xs ++ c :: ys)).length / c.size ≥ minE)
    (hfit : c.index * c.size + c.size ≤ (generationBits minBits (xs ++ c :: ys)).length) :
    ∃ msg, validateCore env minE e l = .ok
      { status := c.status % 2 ^ c.size, purpose := e.statusPurpose,
        valid := (c.status % 2 ^ c.size == 0), message := msg } := by
  unfold validateCore
  rw [hl, expansion_generation, hi, hs]
  simp only [bind, Except.bind]
  rw [if_neg (by omega), if_neg (by omega), read_generated minBits xs ys c hys]
  exact ⟨_, rfl⟩

/-! ## Observation 1: the 16KB minimum and statusSize > 1 do not fit together -/

/-- With the document's numbers — generation pads to 131072 bits (3.3 step 1: "a minimum size of
16KB") and validation requires the length divided by statusSize to reach 131072 (3.2 steps 2
and 9) — every list generated at the minimum size for entries of size 2 is rejected with
STATUS_LIST_LENGTH_ERROR. -/
theorem minimum_list_rejected_for_size2 (env : Env) (e : Entry) (l : ListCredential)
    (issued : List Issued) (hl : l.encodedList = bitstringGeneration env.mb env.gz 131072 issued)
    (hneed : neededBits issued ≤ 131072) (hs : e.size = 2) :
    validateCore env 131072 e l = .error .STATUS_LIST_LENGTH_ERROR := by
  unfold validateCore
  rw [hl, expansion_generation, hs]
  have hlen : (generationBits 131072 issued).length = 131072 := by
    rw [length_generationBits, Nat.max_eq_left hneed]; rfl
  simp only [bind, Except.bind, hlen]
  rfl

/-! ## Observation 2: step 10 tests only the first bit of an entry -/

/-- In a 131072-bit list with statusSize 3, index 43690 passes the range test of step 10 as
written (43690 * 3 = 131070 is inside the bitstring) although its entry needs bits 131070,
131071 and 131072, the last of which does not exist. -/
example : literalRangeOk 131072 43690 3 = true ∧ 43690 * 3 + 3 > 131072 := by decide

end Owl2Verify.SemWeb.Full.VcExtras.StatusList
