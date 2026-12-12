import Owl2Verify.SemWeb.Full.VcExtras.Common
/-!
  Owl2Verify.SemWeb.Full.VcExtras.StatusList

  Bitstring Status List v1.0 (W3C Recommendation, 15 May 2025): data model (section 2),
  algorithms (section 3), vocabulary and context (section 5).

  Modelling choices (see the coverage file for the reasons):
  * A credential is a `Json` value.  `parseEntry` and `parseListCredential` check every MUST of
    sections 2.1 and 2.2 that is stated on data and raise `MALFORMED_VALUE_ERROR` (section 3)
    otherwise; their success is the well-formedness predicate.
  * GZIP and Multibase are parameters (`Gzip`, `Multibase` in `Common`); dereferencing a URL,
    proof verification and proof generation are fields of `Env`.
  * The bitstring is a `List Bool`; index 0 is the left-most bit of the first byte (2.2, 7.1).
    An entry of `statusSize` s at index i occupies bits i*s .. i*s+s-1, read as a binary
    number with the left-most bit most significant (the document does not say how several bits
    form one value: Observation in the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.VcExtras.StatusList

open Owl2Verify.SemWeb.Full.VcExtras

/-! ## 3 and 3.5: error codes -/

/-- The error codes the algorithms of section 3 raise.  `RANGE_ERROR` (3.2 step 10) and
`MALFORMED_VALUE_ERROR` (3 introduction) are raised by the text but not listed in 3.5. -/
inductive ErrorCode where
  | STATUS_RETRIEVAL_ERROR
  | STATUS_VERIFICATION_ERROR
  | STATUS_LIST_LENGTH_ERROR
  | RANGE_ERROR
  | MALFORMED_VALUE_ERROR
  deriving DecidableEq, Repr

/-- The code as a string. -/
def ErrorCode.name : ErrorCode → String
  | .STATUS_RETRIEVAL_ERROR => "STATUS_RETRIEVAL_ERROR"
  | .STATUS_VERIFICATION_ERROR => "STATUS_VERIFICATION_ERROR"
  | .STATUS_LIST_LENGTH_ERROR => "STATUS_LIST_LENGTH_ERROR"
  | .RANGE_ERROR => "RANGE_ERROR"
  | .MALFORMED_VALUE_ERROR => "MALFORMED_VALUE_ERROR"

/-- 3.5: the errors listed in the section ("STATUS_RETRIEVAL_ERROR", "STATUS_VERIFICATION_ERROR",
"STATUS_LIST_LENGTH_ERROR"). -/
def ErrorCode.listedIn35 : ErrorCode → Bool
  | .STATUS_RETRIEVAL_ERROR | .STATUS_VERIFICATION_ERROR | .STATUS_LIST_LENGTH_ERROR => true
  | _ => false

/-- 3.5: "https://www.w3.org/ns/credentials/status-list#". -/
def errorTypeBase : String := "https://www.w3.org/ns/credentials/status-list#"

/-- String suffix test. -/
def endsWithS (s suf : String) : Bool := isPrefixL suf.toList.reverse s.toList.reverse

/-- 3.5: "The type value of the error object MUST be a URL that starts with the value
https://www.w3.org/ns/credentials/status-list# and ends with the value in the section listed
below."  `isUrl` is a parameter. -/
def ProblemTypeOk (isUrl : String → Bool) (p : ProblemDetails) : Prop :=
  isUrl p.type = true ∧ startsWithS p.type errorTypeBase = true ∧
    ∃ c : ErrorCode, c.listedIn35 = true ∧ endsWithS p.type c.name = true

/-- 3.5: the Problem Details object an implementation would produce for a code (title and detail
are SHOULDs and left empty). -/
def ErrorCode.problem (c : ErrorCode) : ProblemDetails := { type := errorTypeBase ++ c.name }

/-! ## 2.1 / 2.2: status purposes -/

/-- 2.1 / 2.2: the status purpose values that "MUST be used for their intended purpose". -/
inductive KnownPurpose where
  | refresh | revocation | suspension | message
  deriving DecidableEq, Repr

/-- The purpose as a string. -/
def KnownPurpose.name : KnownPurpose → String
  | .refresh => "refresh" | .revocation => "revocation"
  | .suspension => "suspension" | .message => "message"

/-- 2.1 table: whether the status is reversible ("not reversible" / "reversible"); not stated
for `message`. -/
def KnownPurpose.reversible : KnownPurpose → Option Bool
  | .refresh => some false | .revocation => some false
  | .suspension => some true | .message => none

/-- 2.1 table: whether a set status invalidates the credential (refresh: "does not invalidate";
revocation: "cancel the validity"; suspension: "temporarily prevent the acceptance"); not
stated for `message`. -/
def KnownPurpose.invalidates : KnownPurpose → Option Bool
  | .refresh => some false | .revocation => some true
  | .suspension => some true | .message => none

/-- Recognise a known purpose. -/
def KnownPurpose.ofString? (s : String) : Option KnownPurpose :=
  if s = "refresh" then some .refresh
  else if s = "revocation" then some .revocation
  else if s = "suspension" then some .suspension
  else if s = "message" then some .message
  else none

/-! ## 2.1 BitstringStatusListEntry -/

/-- 2.1 `statusMessage` element: "status, a string representing the hexadecimal value of the
status prefixed with 0x" and "message, a string".  Additional members are allowed ("MAY contain
additional properties") and are not kept. -/
structure StatusMessage where
  status : Nat
  statusText : String
  message : String
  deriving DecidableEq, Repr

/-- 2.1 BitstringStatusListEntry, after checking. -/
structure Entry where
  id : Option String
  statusPurpose : String
  statusListIndex : Nat
  statusListCredential : String
  statusSize : Option Nat
  statusMessage : Option (List StatusMessage)
  statusReference : Option (List String)
  deriving DecidableEq, Repr

/-- 2.1 `statusSize`: "If statusSize is not present ... then statusSize MUST be processed as 1." -/
def Entry.size (e : Entry) : Nat := e.statusSize.getD 1

/-- Abbreviation for the error monad of the algorithms. -/
abbrev Res (α : Type) := Except ErrorCode α

/-- Raise `MALFORMED_VALUE_ERROR` (3: "If an implementation ... processes a property ... whose
value is malformed due to not complying with associated "MUST" statements, a
MALFORMED_VALUE_ERROR MUST be raised"). -/
def malformed {α : Type} : Res α := .error .MALFORMED_VALUE_ERROR

/-- Check one `statusMessage` element: an object with string members `status` (0x-prefixed
hex) and `message`. -/
def parseStatusMessage (j : Json) : Res StatusMessage :=
  match j.getStr? "status", j.getStr? "message" with
  | some st, some m =>
      match parseHex0x st with
      | some n => .ok ⟨n, st, m⟩
      | none => malformed
  | _, _ => malformed

/-- "the statusMessage property MUST be an array" of well-formed elements. -/
def parseStatusMessages (j : Json) : Res (List StatusMessage) :=
  match j.asArr? with
  | some xs => xs.mapM parseStatusMessage
  | none => malformed

/-- Check `statusReference`: "If present, its value MUST be a URL or an array of URLs". -/
def parseStatusReference (isUrl : String → Bool) (j : Json) : Res (List String) :=
  match Json.strOrStrs? j with
  | some us => if us.all isUrl then .ok us else malformed
  | none => malformed

/-- 2.1: parse and check a BitstringStatusListEntry.  Each MUST of the 2.1 table:
* `type` "MUST be BitstringStatusListEntry" (read as: the string value);
* `id`, if present, "MUST NOT be the URL for the status list";
* `statusPurpose` "MUST be a string";
* `statusListIndex` "MUST be an arbitrary size integer greater than or equal to 0, expressed as
  a string in base 10";
* `statusListCredential` "MUST be a URL";
* `statusSize`, if present, "MUST be an integer greater than zero";
* `statusMessage`, if present, "MUST be an array, the length of which MUST equal the number of
  possible status messages indicated by statusSize" (2^statusSize), and it "MUST be present if
  statusSize is greater than 1";
* `statusReference`, if present, "MUST be a URL or an array of URLs".
`isUrl` (the URL Standard's notion of a valid URL) is a parameter. -/
def parseEntry (isUrl : String → Bool) (j : Json) : Res Entry := do
  if !j.isObj then malformed
  if j.getStr? "type" != some "BitstringStatusListEntry" then malformed
  let purpose ← match j.getStr? "statusPurpose" with
    | some p => pure p
    | none => malformed
  let idx ← match (j.getStr? "statusListIndex").bind parseDec with
    | some n => pure n
    | none => malformed
  let slc ← match j.getStr? "statusListCredential" with
    | some u => if isUrl u then pure u else malformed
    | none => malformed
  let id ← match j.get? "id" with
    | none => pure none
    | some (.str s) => if s = slc then malformed else pure (some s)
    | some _ => malformed
  let size ← match j.get? "statusSize" with
    | none => pure none
    | some (.num n) => if n > 0 then pure (some n.toNat) else malformed
    | some _ => malformed
  let sz := size.getD 1
  let msgs ← match j.get? "statusMessage" with
    | none => if sz > 1 then malformed else pure none
    | some v => do
        let ms ← parseStatusMessages v
        if ms.length = 2 ^ sz then pure (some ms) else malformed
  let refs ← match j.get? "statusReference" with
    | none => pure none
    | some v => some <$> parseStatusReference isUrl v
  pure { id := id, statusPurpose := purpose, statusListIndex := idx,
         statusListCredential := slc, statusSize := size, statusMessage := msgs,
         statusReference := refs }

/-- 2.1: a conforming entry is one `parseEntry` accepts. -/
def EntryWF (isUrl : String → Bool) (j : Json) : Prop := ∃ e, parseEntry isUrl j = .ok e

/-- 2.1: "If the statusMessage array is not present, the message values associated with the
status bit values of 1 and 0 are "set" and "unset", respectively." -/
def defaultMessage (status : Nat) : Option String :=
  if status = 1 then some "set" else if status = 0 then some "unset" else none

/-- The `credentialStatus` entries of a credential: an object or an array of objects. -/
def credentialStatusEntries (cred : Json) : List Json :=
  match cred.get? "credentialStatus" with
  | some (.arr xs) => xs
  | some j@(.obj _) => [j]
  | _ => []

/-! ## 2.2 BitstringStatusListCredential -/

/-- 2.2 BitstringStatusListCredential, after checking. -/
structure ListCredential where
  id : Option String
  types : List String
  validFrom : Option String
  validUntil : Option String
  statusPurposes : List String
  encodedList : String
  ttl : Option Int
  statusSize : Option Nat
  statusMessages : Option (List StatusMessage)
  deriving DecidableEq, Repr

/-- 2.2: parse and check a BitstringStatusListCredential.  MUSTs checked:
* `type` "MUST ... include the BitstringStatusListCredential value";
* `credentialSubject.type` "MUST be BitstringStatusList" (read as: the type list is exactly
  that value);
* `credentialSubject.statusPurpose` "MUST be one or more strings";
* `credentialSubject.encodedList` is a string (its content is checked by `EncodedListWF`);
* for purpose `message`: "The status message descriptions MUST be defined in
  credentialSubject.statusMessages. credentialSubject.statusSize MUST be specified";
* `credentialSubject.statusSize`, when present, is read like the entry's `statusSize`.
The credential subject is read as a single object (Observation 8). -/
def parseListCredential (j : Json) : Res ListCredential := do
  if !j.isObj then malformed
  let types := j.types
  if !types.contains "BitstringStatusListCredential" then malformed
  let cs ← match j.get? "credentialSubject" with
    | some s@(.obj _) => pure s
    | _ => malformed
  if cs.types != ["BitstringStatusList"] then malformed
  let purposes ← match (cs.get? "statusPurpose").bind Json.strOrStrs? with
    | some (p :: ps) => pure (p :: ps)
    | _ => malformed
  let enc ← match cs.getStr? "encodedList" with
    | some e => pure e
    | none => malformed
  let ttl ← match cs.get? "ttl" with
    | none => pure none
    | some (.num n) => pure (some n)
    | some _ => malformed
  let size ← match cs.get? "statusSize" with
    | none => pure none
    | some (.num n) => if n > 0 then pure (some n.toNat) else malformed
    | some _ => malformed
  let msgs ← match cs.get? "statusMessages" with
    | none => pure none
    | some v => some <$> parseStatusMessages v
  if purposes.contains "message" && (msgs.isNone || size.isNone) then malformed
  pure { id := j.getStr? "id", types := types, validFrom := j.getStr? "validFrom",
         validUntil := j.getStr? "validUntil", statusPurposes := purposes, encodedList := enc,
         ttl := ttl, statusSize := size, statusMessages := msgs }

/-- 2.2 `encodedList`: "MUST be a Multibase-encoded base64url (with no padding) representation
of the GZIP-compressed bitstring ... The uncompressed bitstring MUST be at least 16KB in size."
16KB is read as 16384 bytes (7.1: "131,072 bits in size (16KB)"). -/
def EncodedListWF (mb : Multibase) (gz : Gzip) (enc : String) : Prop :=
  ∃ c b, mb.decode enc = some c ∧ gz.decompress c = some b ∧ b.length ≥ 16384

/-- 2.2: a conforming status list credential. -/
def ListCredentialWF (mb : Multibase) (gz : Gzip) (j : Json) : Prop :=
  ∃ l, parseListCredential j = .ok l ∧ EncodedListWF mb gz l.encodedList

/-- 2.2 `ttl`: "Implementations that publish the status list SHOULD align any protocol-specific
caching information, such as the HTTP Cache-Control header, with the value in this field."
Read as: an HTTP `max-age` (seconds) equals the ttl (milliseconds) divided by 1000. -/
def TtlAligned (l : ListCredential) (maxAgeSeconds : Option Nat) : Prop :=
  match l.ttl, maxAgeSeconds with
  | some t, some m => (m : Int) * 1000 = t
  | _, _ => True

/-- 2.1 `statusListCredential`: "When the URL is dereferenced, the resulting verifiable
credential MUST have type property that includes the BitstringStatusListCredential value." -/
def DereferencesToList (deref : String → Option Json) (e : Entry) : Prop :=
  ∀ j, deref e.statusListCredential = some j → j.types.contains "BitstringStatusListCredential"

/-! ## Bits -/

/-- The `w` bits of `v`, most significant first (the bits of an entry of size `w`). -/
def natBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, v => (v / 2 ^ w % 2 == 1) :: natBits w v

/-- Read `w` bits starting at position `pos` as a binary number, left-most bit most
significant. -/
def readBits (bits : List Bool) (pos w : Nat) : Nat :=
  ((bits.drop pos).take w).foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- Write the `w` bits of `v` at position `pos` (unchanged if the bits do not fit). -/
def writeBits (bits : List Bool) (pos w v : Nat) : List Bool :=
  if pos + w ≤ bits.length then bits.take pos ++ natBits w v ++ bits.drop (pos + w) else bits

theorem length_natBits (w v : Nat) : (natBits w v).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [natBits, ih]

theorem length_writeBits (bits : List Bool) (pos w v : Nat) :
    (writeBits bits pos w v).length = bits.length := by
  unfold writeBits
  split
  · simp [length_natBits]; omega
  · rfl

theorem foldl_natBits (w v a : Nat) :
    (natBits w v).foldl (fun acc b => 2 * acc + (if b then 1 else 0)) a
      = a * 2 ^ w + v % 2 ^ w := by
  induction w generalizing a with
  | zero => simp [natBits, Nat.mod_one]
  | succ w ih =>
      simp only [natBits, List.foldl_cons]
      rw [ih]
      have h1 : v % 2 ^ (w + 1) = v % 2 ^ w + 2 ^ w * (v / 2 ^ w % 2) := Nat.mod_pow_succ
      have h2 : v / 2 ^ w % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [h1, Nat.pow_succ]
      by_cases hb : v / 2 ^ w % 2 = 1
      · have hc : (v / 2 ^ w % 2 == 1) = true := by simp [hb]
        rw [if_pos hc, hb]
        generalize 2 ^ w = X
        have e2 : a * (X * 2) = 2 * (a * X) := by rw [Nat.mul_comm X 2, Nat.mul_left_comm]
        have e3 : (2 * a + 1) * X = 2 * (a * X) + X := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      · have hb0 : v / 2 ^ w % 2 = 0 := by omega
        have hc : ¬ ((v / 2 ^ w % 2 == 1) = true) := by simp [hb0]
        rw [if_neg hc, hb0]
        generalize 2 ^ w = X
        have e2 : a * (X * 2) = 2 * (a * X) := by rw [Nat.mul_comm X 2, Nat.mul_left_comm]
        have e3 : (2 * a + 0) * X = 2 * (a * X) := by rw [Nat.add_zero, Nat.mul_assoc]
        omega

/-- Reading back what was written gives the value modulo 2^w. -/
theorem readBits_writeBits (bits : List Bool) (pos w v : Nat) (h : pos + w ≤ bits.length) :
    readBits (writeBits bits pos w v) pos w = v % 2 ^ w := by
  unfold writeBits readBits
  rw [if_pos h]
  have hp : (bits.take pos).length = pos := by simp; omega
  rw [List.append_assoc, List.drop_left' hp, List.take_left' (length_natBits w v),
    foldl_natBits]
  simp

/-- Writing outside a range leaves the bits of the range unchanged. -/
theorem readBits_writeBits_disjoint (bits : List Bool) (p w q u v : Nat)
    (h : p + w ≤ q ∨ q + u ≤ p) :
    readBits (writeBits bits q u v) p w = readBits bits p w := by
  unfold readBits writeBits
  split
  · rename_i hq
    congr 1
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take, List.getElem?_drop]
    by_cases hi : i < w
    · simp only [hi, if_true]
      rw [List.getElem?_append, List.getElem?_append]
      have hlt : (bits.take q).length = q := by simp; omega
      simp only [List.length_append, hlt, length_natBits]
      by_cases h1 : p + i < q
      · simp [h1]
        all_goals (intro h3; omega)
      · by_cases h2 : p + i < q + u
        · omega
        · simp only [h1, h2, if_false, List.getElem?_drop]
          congr 1; omega
    · simp [hi]
  · rfl

/-! ## 3.3 Bitstring Generation Algorithm -/

/-- An issued credential as the generation algorithm sees it: the position (`statusListIndex`),
the size of its entry and "the appropriate status" (a number below 2^size; the document does
not say where it comes from, so it is part of the input). -/
structure Issued where
  index : Nat
  size : Nat
  status : Nat
  deriving DecidableEq, Repr

/-- Number of bits needed by the issued credentials. -/
def neededBits (issued : List Issued) : Nat :=
  issued.foldl (fun m c => max m (c.index * c.size + c.size)) 0

/-- Round up to a whole number of bytes. -/
def roundUp8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- 3.3 step 1: "Let bitstring be a list of bits with a minimum size of 16KB, where each bit is
initialized to 0".  `minBits` is 131072 in the document (default); the list is made long
enough for every issued index and rounded up to whole bytes. -/
def initialBitstring (minBits : Nat) (issued : List Issued) : List Bool :=
  List.replicate (roundUp8 (max minBits (neededBits issued))) false

/-- 3.3 step 2: "For each value in bitstring, if there is a corresponding statusListIndex value
in a credential in issuedCredentials, set the value to the appropriate status. The position of
the value is computed as statusListIndex times the statusSize."  Later credentials win where
entries overlap (the document does not say). -/
def setStatuses (bits : List Bool) (issued : List Issued) : List Bool :=
  issued.foldl (fun b c => writeBits b (c.index * c.size) c.size c.status) bits

/-- The uncompressed bitstring of 3.3 steps 1-2. -/
def generationBits (minBits : Nat := 131072) (issued : List Issued) : List Bool :=
  setStatuses (initialBitstring minBits issued) issued

/-- 3.3 Bitstring Generation Algorithm, steps 1-4: "Generate a compressed bitstring by using the
GZIP compression algorithm on the bitstring and then Multibase-encode the result using base64url
(with no padding). ... Return the compressed bitstring." -/
def bitstringGeneration (mb : Multibase) (gz : Gzip) (minBits : Nat := 131072)
    (issued : List Issued) : String :=
  mb.encode (gz.compress (pack (generationBits minBits issued)))

/-- 3.4 Bitstring Expansion Algorithm: "Generate an uncompressed bitstring by using the
Multibase-decode algorithm on the compressed bitstring and then expanding the output using the
GZIP decompression algorithm."  A decoding failure is not given an error code by the document;
it is reported as `MALFORMED_VALUE_ERROR` (the value of `encodedList` is malformed). -/
def bitstringExpansion (mb : Multibase) (gz : Gzip) (compressed : String) : Res (List Bool) :=
  match mb.decode compressed with
  | none => malformed
  | some c => match gz.decompress c with
    | none => malformed
    | some b => .ok (unpack b)

theorem length_setStatuses (bits : List Bool) (issued : List Issued) :
    (setStatuses bits issued).length = bits.length := by
  unfold setStatuses
  induction issued generalizing bits with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons]; rw [ih, length_writeBits]

theorem length_generationBits (minBits : Nat) (issued : List Issued) :
    (generationBits minBits issued).length = roundUp8 (max minBits (neededBits issued)) := by
  simp [generationBits, length_setStatuses, initialBitstring]

theorem roundUp8_mod (n : Nat) : roundUp8 n % 8 = 0 := by simp [roundUp8]

theorem le_roundUp8 (n : Nat) : n ≤ roundUp8 n := by unfold roundUp8; omega

/-- Expansion undoes generation (given the Multibase and GZIP round-trip laws). -/
theorem expansion_generation (mb : Multibase) (gz : Gzip) (minBits : Nat)
    (issued : List Issued) :
    bitstringExpansion mb gz (bitstringGeneration mb gz minBits issued)
      = .ok (generationBits minBits issued) := by
  simp only [bitstringExpansion, bitstringGeneration,
    mb.decode_encode _ (gz.compress_bytes _), gz.decompress_compress _ (pack_bytes _)]
  rw [unpack_pack]
  rw [length_generationBits]; exact roundUp8_mod _

/-! ## 3.1 Generate Algorithm -/

/-- Parameters of the Generate algorithm: Multibase, GZIP and "Generate a proof for the
statusListCredential" (a function adding a proof). -/
structure GenEnv where
  mb : Multibase
  gz : Gzip
  prove : Json → Json

/-- 3.1 Generate Algorithm.  Step 2: the input `statusListCredential` is "an unsigned
BitstringStatusListCredential without the encodedList property set"; step 3 runs the
Bitstring Generation Algorithm; step 4 sets `encodedList` (in the credential subject); step 5
generates a proof (publishing is outside the model).  The issued credentials of step 1 are
given in the form of `Issued`. -/
def generate (env : GenEnv) (minBits : Nat := 131072) (statusListCredential : Json)
    (issued : List Issued) : Json :=
  let compressed := bitstringGeneration env.mb env.gz minBits issued
  let cs := (statusListCredential.get? "credentialSubject").getD (.obj [])
  env.prove (statusListCredential.set "credentialSubject"
    (cs.set "encodedList" (.str compressed)))

/-! ## 3.2 Validate Algorithm -/

/-- Parameters of the Validate algorithm. -/
structure Env where
  mb : Multibase
  gz : Gzip
  /-- "Dereference the statusListCredential URL" (none: the dereference fails). -/
  dereference : String → Option Json
  /-- "ensure that all proofs verify successfully". -/
  proofsVerify : Json → Bool
  /-- The URL Standard's validity test. -/
  isUrl : String → Bool

/-- 3.2 steps 11-14: the result map. -/
structure ValidationResult where
  status : Nat
  purpose : String
  valid : Bool
  message : Option String
  deriving DecidableEq, Repr

/-- 3.2 step 14: "set the message key in result to the corresponding message of the value as
indicated in the statusMessages array".  The array is the entry's `statusMessage` (2.1), or
else the list credential's `statusMessages` (2.2); the element whose `status` value equals the
status is used. -/
def lookupMessage (e : Entry) (l : ListCredential) (status : Nat) : Option String :=
  let msgs := e.statusMessage.getD (l.statusMessages.getD [])
  (msgs.find? (fun m => m.status == status)).map (·.message)

/-- 3.2 steps 6-15, once the entry and the status list credential are in hand.
Step 9 reads "the length of the revocation bitstring divided by statusSize" as natural-number
division of the length in bits.  Step 10 raises `RANGE_ERROR` when the entry does not lie
wholly inside the bitstring (the text tests only the first position: `literalRangeOk`). -/
def validateCore (env : Env) (minimumNumberOfEntries : Nat) (e : Entry) (l : ListCredential) :
    Res ValidationResult := do
  -- 6, 7, 8
  let bits ← bitstringExpansion env.mb env.gz l.encodedList
  let credentialIndex := e.statusListIndex
  let size := e.size
  -- 9
  if bits.length / size < minimumNumberOfEntries then .error .STATUS_LIST_LENGTH_ERROR
  -- 10
  if credentialIndex * size + size > bits.length then .error .RANGE_ERROR
  let status := readBits bits (credentialIndex * size) size
  -- 11-15
  pure { status := status, purpose := e.statusPurpose, valid := status == 0,
         message := if e.statusPurpose = "message" then lookupMessage e l status else none }

/-- 3.2 step 10 as written: "If the credentialIndex multiplied by the size is a value outside
of the range of the bitstring, a RANGE_ERROR MUST be raised." -/
def literalRangeOk (bitsLength credentialIndex size : Nat) : Bool :=
  credentialIndex * size < bitsLength

/-- 3.2 Validate Algorithm.  `credentialToValidate` is the credential and `entryPos` picks the
`credentialStatus` entry (step 1); `minimumNumberOfEntries` is 131072 "unless a different
lower bound is established by a specific ecosystem specification" (step 2). -/
def validate (env : Env) (minimumNumberOfEntries : Nat := 131072) (credentialToValidate : Json)
    (entryPos : Nat) : Res ValidationResult := do
  -- 1
  let ej ← match (credentialStatusEntries credentialToValidate)[entryPos]? with
    | some j => pure j
    | none => malformed
  let e ← parseEntry env.isUrl ej
  -- 3
  let purpose := e.statusPurpose
  -- 4
  let lj ← match env.dereference e.statusListCredential with
    | some j => pure j
    | none => .error .STATUS_RETRIEVAL_ERROR
  if !env.proofsVerify lj then .error .STATUS_VERIFICATION_ERROR
  let l ← parseListCredential lj
  -- 5
  if !l.statusPurposes.contains purpose then .error .STATUS_VERIFICATION_ERROR
  validateCore env minimumNumberOfEntries e l

/-! ## 3.2 point-in-time dereferencing -/

/-- 3.2: "if query parameters are supported by the URL scheme, then the name of the query
parameter MUST be timestamp and the value MUST be a valid URL-encoded [XMLSCHEMA11-2]
dateTimeStamp string value. The result of dereferencing such a timestamp-parameterized URL MUST
be either a status list credential containing the status list as it existed at the given point
in time, or a STATUS_RETRIEVAL_ERROR."  `withTimestamp url ts` builds the URL with query
parameter `timestamp` (URL-encoding is part of that parameter), `asOf url ts` is the list as it
existed then, `deref` is the server's behaviour. -/
def TimestampRule (isDateTimeStamp : String → Bool) (withTimestamp : String → String → String)
    (asOf : String → String → Option Json) (deref : String → Res Json) : Prop :=
  ∀ url ts, isDateTimeStamp ts = true →
    match deref (withTimestamp url ts) with
    | .ok j => asOf url ts = some j
    | .error c => c = .STATUS_RETRIEVAL_ERROR

/-! ## 3.6 Securing -/

/-- 3.6: "implementers SHOULD use the same securing mechanism with the same cryptographic
parameters and the same media type for both verifiable credentials."  A securing choice is
recorded as (mechanism, parameters, media type). -/
def SameSecuring (credential list : String × String × String) : Prop := credential = list

/-! ## 5 Contexts and vocabularies -/

/-- 5.1: "https://www.w3.org/ns/credentials/status#". -/
def vocabNamespace : String := "https://www.w3.org/ns/credentials/status#"

/-- 5.1: "For any TERM, the relevant URL is of the form
https://www.w3.org/ns/credentials/status#TERM." -/
def termUrl (term : String) : String := vocabNamespace ++ term

/-- The terms defined by the document (sections 2.1, 2.2). -/
def terms : List String :=
  ["BitstringStatusListEntry", "BitstringStatusListCredential", "BitstringStatusList",
   "statusPurpose", "statusListIndex", "statusListCredential", "statusSize", "statusMessage",
   "statusReference", "encodedList", "ttl"]

/-- 5.1 table: media type and SHA2-256 digest of each representation of the vocabulary. -/
def vocabularyDigests : List (String × String) :=
  [("application/ld+json", "98b555e914aed27fe6b73dbd655a3d1103d1a26ce1ad709a38435dcbb3451a68"),
   ("text/turtle", "ad4b2142eaa57cf771d91c2b061ebeb4cd17d74c8e87899ea14368df14168844"),
   ("text/html", "fa3b8be58441dfdf11f5314330d612e0a9b9e94993076f3702418c511de71174")]

/-- 5.2: the context URL. -/
def contextUrl : String := "https://www.w3.org/ns/credentials/status/v1"

/-- 5.2: its SHA2-256 digest. -/
def contextDigest : String := "fda5add353231e6a6884a46b12e6c75464281900cb348284d9c360f62381d9f7"

/-- 5.2: "Implementations that perform JSON-LD processing MUST treat the following JSON-LD
context URL as already resolved, where the resolved document matches the corresponding hash
value below".  `preloaded` is the implementation's table of resolved contexts, `sha256Hex`
the hash function (a parameter). -/
def ContextPinned (sha256Hex : Bytes → String) (preloaded : String → Option Bytes) : Prop :=
  ∃ d, preloaded contextUrl = some d ∧ sha256Hex d = contextDigest

/-- 5.1: "Implementations that use RDF processing and rely on this specification MUST use these
URLs": every term is mapped to its URL in the namespace. -/
def UsesVocabUrls (expand : String → Option String) : Prop :=
  ∀ t ∈ terms, expand t = some (termUrl t)

end Owl2Verify.SemWeb.Full.VcExtras.StatusList
