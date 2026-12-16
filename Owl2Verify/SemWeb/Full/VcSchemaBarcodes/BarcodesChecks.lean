import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.BarcodesData
import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Sha256
/-!
  Owl2Verify.SemWeb.Full.VcSchemaBarcodes.BarcodesChecks

  Checks of the Verifiable Credential Barcodes translation against the document's test
  vectors (Appendix C) and examples.  Expected values are the document's displayed values.
  SHA-256 is the reference `Sha256.sha256` (checked against FIPS 180-4 values in its module).
  The AAMVA PDF417 file layout (header, subfile designators, elements separated by LF, subfile
  ended by CR) is read by a small reference parser written here from the layout visible in
  Examples 13 / 21 (the AAMVA standard itself is not available).
-/

namespace Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes.Checks

open Owl2Verify.SemWeb.Full.VcSchemaBarcodes
open Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes
open Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes.Data

/-! ## A reference reader for the AAMVA PDF417 layout of Examples 13 / 21 -/

/-- Decimal value of digit characters. -/
def digitsVal (cs : List Char) : Option Nat :=
  cs.foldlM (fun acc c => if '0' ≤ c ∧ c ≤ '9' then some (acc * 10 + (c.toNat - 48)) else none) 0

/-- Subfile designators: the number of entries is at offset 19 (2 digits); each designator is
10 characters (type 2, offset 4, length 4) from offset 21. -/
def designators (cs : List Char) : Option (List (String × Nat × Nat)) :=
  match digitsVal ((cs.drop 19).take 2) with
  | none => none
  | some n => (List.range n).mapM (fun k =>
      let d := (cs.drop (21 + 10 * k)).take 10
      match digitsVal ((d.drop 2).take 4), digitsVal ((d.drop 6).take 4) with
      | some off, some len => some (String.ofList (d.take 2), off, len)
      | _, _ => none)

/-- The characters of a subfile. -/
def subfile (cs : List Char) (ty : String) : Option (List Char) :=
  match designators cs with
  | none => none
  | some ds => match ds.find? (fun d => d.1 == ty) with
    | some (_, off, len) => some ((cs.drop off).take len)
    | none => none

/-- Split at every `sep`. -/
def splitL (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c = sep then [] :: splitL sep cs
      else match splitL sep cs with
        | [] => [[c]]
        | w :: ws => (c :: w) :: ws

/-- The data elements of a subfile: skip the 2-character subfile type, stop at CR, split at
LF, element ID = first 3 characters. -/
def elements (sub : List Char) : AamvaData :=
  let body := (sub.drop 2).takeWhile (· ≠ '\r')
  (splitL '\n' body).map (fun e => (String.ofList (e.take 3), String.ofList (e.drop 3)))

/-- The characters of a subfile read from its offset up to the end of the data, ignoring the
declared length (elements stop at the CR anyway); used because the ZZ length in Examples 13 /
21 is too short (see `pdf21_layout`). -/
def subfileLenient (cs : List Char) (ty : String) : Option (List Char) :=
  match designators cs with
  | none => none
  | some ds => match ds.find? (fun d => d.1 == ty) with
    | some (_, off, _) => some (cs.drop off)
    | none => none

/-- Example 21 as characters. -/
def pdf21 : List Char := Json.chunksChars ex21Pdf

/-- Example 13 as characters. -/
def pdf13 : List Char := Json.chunksChars ex13Pdf

/-- The DL subfile elements of Example 21. -/
def dl21 : AamvaData := elements ((subfile pdf21 "DL").getD [])

/-- The ZZA element of the ZZ subfile. -/
def zza (pdf : List Char) : List Char :=
  ((aamvaField (elements ((subfileLenient pdf "ZZ").getD [])) "ZZA").getD "").toList

/-- The PDF417 layout: two subfiles, DL at offset 41 (234 characters, ending in CR) and ZZ at
275 with declared length 202.  Observation (narrow, test vector): the ZZ subfile actually has
206 characters (the data is 481 characters long), so reading 202 characters cuts off the end
of the base64url payload and its CR. -/
theorem pdf21_layout :
    designators pdf21 = some [("DL", 41, 234), ("ZZ", 275, 202)] ∧ pdf21.length = 481 ∧
    ((subfile pdf21 "DL").map (fun s => s.getLast?)) = some (some '\r') ∧
    ((subfile pdf21 "ZZ").map (fun s => s.getLast?)) = some (some 'r') := by
  decide +kernel

/-- Example 7's fields, split into element ID and data. -/
def ex7Data : AamvaData :=
  ex7.map (fun l => (String.ofList (l.toList.take 3), String.ofList (l.toList.drop 3)))

/-- Example 7's element IDs are exactly the 22 mandatory IDs used for `aamvaMandatory`. -/
theorem ex7_ids : ex7Data.map (·.1) = aamvaMandatory := by decide +kernel

/-! ## protectedComponentIndex (2.1, A.1) -/

/-- The credentialSubject of Examples 2 / 9. -/
def csDL : Json :=
  .obj [("type", .str "AamvaDriversLicenseScannableInformation"),
        ("protectedComponentIndex", .str "uggAg")]

/-- C.1.1.1: "The bitstring value for use in protectedComponentIndex is then
100000100000000000100000, and the value of protectedComponentIndex is "uggAg"". -/
theorem pci_uggAg :
    pciBits "uggAg" = some ("100000100000000000100000".toList.map (· == '1')) ∧
    mbB64uEncode (bitsToBytes ("100000100000000000100000".toList.map (· == '1'))) = "uggAg" ∧
    aamvaPciWF "uggAg" = true := by
  decide +kernel

/-- C.1.1.1: the bits select DAC, DAQ and DCS ("first name (DAC), last name (DCS), and license
number (DAQ)"). -/
theorem pci_uggAg_fields :
    protectedComponents (("100000100000000000100000".toList.map (· == '1')).take 22)
      aamvaMandatory = ["DAC", "DAQ", "DCS"] := by
  decide +kernel

/-- Example 6's index "uP_BA" is a well-formed AAMVA index (padding bits 0). -/
theorem pci_example6 : aamvaPciWF "uP_BA" = true := by decide +kernel

/-- A 24-bit index with a padding bit set is rejected (A.1 "MUST be 0"): "ggAh" ends in 1. -/
theorem pci_bad_padding : aamvaPciWF "uggAh" = false := by decide +kernel

/-- Example 3 / 12 CBOR-LD: the credentialSubject value `h'75820020'` is the byte of `u`
followed by the three bytes that "uggAg" decodes to. -/
theorem pci_cbor : hexBytes? "75820020" = some ('u'.toNat :: (mbB64uDecode "uggAg").getD []) := by
  decide +kernel

/-! ## 3.2.3.4 Create opticalDataBytes: Utopia driver's license -/

/-- Example 8 / A.2: extraction from Example 21's PDF417 with "uggAg" gives Example 8's
canonicalizedData. -/
theorem dl_canonicalized :
    canonicalizedData (aamvaType false) dl21 csDL = some ex8Canon := by
  decide +kernel

/-- The same from Example 7's field list. -/
theorem dl_canonicalized_ex7 :
    canonicalizedData (aamvaType false) ex7Data csDL = some ex8Canon := by
  decide +kernel

/-- Example 8: SHA-256 of the canonicalized data is the displayed opticalDataBytes. -/
theorem dl_opticalDataBytes :
    createOpticalDataBytes Sha256.sha256 (aamvaType false) dl21 csDL = some ex8Bytes := by
  decide +kernel

/-- Observation: Example 26 (verification side) displays
canonicalizedData = 'DACJOHN\nDAQ987654321\nDCSSMITH\n' (the `F` of the license number is
missing) next to the same opticalDataBytes as Example 8; extraction from the scanned PDF417
(Example 21) gives Example 8's string, not Example 26's. -/
theorem ex26_canon_typo :
    canonicalizedData (aamvaType false) dl21 csDL ≠ some ex26Canon ∧ ex26Bytes = ex8Bytes := by
  decide +kernel

/-- Unsigned-field substitution (threat 6): changing an unprotected field (DAG, the street)
does not change opticalDataBytes. -/
theorem dl_unprotected_change :
    createOpticalDataBytes Sha256.sha256 (aamvaType false)
      (dl21.map (fun p => if p.1 == "DAG" then ("DAG", "1 FORGED RD") else p)) csDL =
    some ex8Bytes := by
  decide +kernel

/-- Changing a protected field (DCS, last name) changes the canonicalized data. -/
theorem dl_protected_change :
    canonicalizedData (aamvaType false)
      (dl21.map (fun p => if p.1 == "DCS" then ("DCS", "SMYTHE") else p)) csDL ≠ some ex8Canon := by
  decide +kernel

/-! ## 3.2.3.4: Utopia EAD (MachineReadableZone) -/

/-- Example 15: MRZ extraction gives the displayed canonicalizedData. -/
theorem mrz_canonicalized : canonicalizedData mrzType ex14 (.obj []) = some ex15Canon := by
  decide +kernel

/-- Example 15 / 34: SHA-256 gives the displayed opticalDataBytes; the creation and
verification sides agree. -/
theorem mrz_opticalDataBytes :
    createOpticalDataBytes Sha256.sha256 mrzType ex14 (.obj []) = some ex15Bytes ∧
    ex15Canon = ex34Canon ∧ ex15Bytes = ex34Bytes := by
  decide +kernel

/-! ## 2.3 / 3.2.2 step 3: character decoding of the payloads -/

/-- Example 21 → Example 22: base64url-decoding the ZZA field (no Multibase header) gives the
CBOR-LD bytes, which equal Example 12's. -/
theorem dl_payload_decodes :
    charDecode (.base64url false) (zza pdf21) = hexBytesL (Json.chunksBytes ex22Hex) ∧
    (hexBytesL (Json.chunksBytes ex22Hex)).isSome = true ∧
    Json.chunksBytes ex22Hex = Json.chunksBytes ex12Hex := by
  decide +kernel

/-- Observation: Example 13 (creation side) shows the ZZA payload with `/` and `+`, i.e. in
standard base64, not base64url as the text says ("Encoding the Driver's License CBOR-LD as
base64url"); it does not decode as base64url. -/
theorem ex13_not_base64url : charDecode (.base64url false) (zza pdf13) = none := by
  decide +kernel

/-- The CBOR-LD payload starts with tag 51997 (0xD9 0xCB1D) and registry entry 100
(0x18 0x64). -/
theorem cbor_header :
    (((hexBytesL (Json.chunksBytes ex12Hex)).getD []).take 6) = [0xD9, 0xCB, 0x1D, 0x82, 0x18, 0x64] ∧
    0xCB1D = 51997 := by
  decide +kernel

/-- Observation (narrow): C.1.1.3 says "these payloads will begin with tag 0x0664", but the
payload's tag is 0xCB1D; 0x0664 is 0x0600 + 100. -/
theorem cbor_tag_text : (0xCB1D : Nat) ≠ 0x0664 ∧ (0x0664 : Nat) = 0x0600 + 100 := by decide

/-! ## 3.1.1 / 3.1.2 and 2.1.1: QR encoding of the EAD credential -/

/-- Example 19 bytes. -/
def ex19Bytes : Bytes := (hexBytesL (Json.chunksBytes ex19Hex)).getD []

/-- Example 29 → Example 30: removing `VC1-R` and base45-decoding (RFC 9285) gives the CBOR-LD
bytes; Example 30 equals Example 19, and Example 20 equals Example 29. -/
theorem ead_qr_decodes :
    charDecode .vc1Base45Multibase (Json.chunksChars ex29) = hexBytesL (Json.chunksBytes ex30Hex) ∧
    Json.chunksBytes ex30Hex = Json.chunksBytes ex19Hex ∧
    Json.chunksBytes ex20 = Json.chunksBytes ex29 := by
  decide +kernel

/-- 2.1.1 / Example 20: VC1- + base45-multibase (RFC 9285) of Example 19 is Example 20. -/
theorem ead_qr_encodes : mrzEncode ex19Bytes = Json.chunksChars ex20 := by
  decide +kernel

/-- Observation (possible defect): 3.1.1 step 4 and 3.1.2 step 3 name the Controlled
Identifiers "Base Encoding" / "Base Decoding" algorithm (a big-integer base conversion).  With
base 45 it does not produce the test vector: encoding Example 19 gives a different string, and
decoding Example 20 gives different bytes. -/
theorem cid_base45_mismatch :
    cidBaseEncode ex19Bytes 45 b45Alphabet ≠ (Json.chunksChars ex20).drop 5 ∧
    cidBaseDecode ((Json.chunksChars ex20).drop 5) 45 b45Alphabet ≠ some ex19Bytes := by
  decide +kernel

/-! ## Status (3.2.2 step 6, C.2.1.3) -/

/-- A reference TerseBitstringStatusListEntry → BitstringStatusListEntry conversion,
consistent with C.2.1.3 (Bitstring Status List v1.1 is not translated; this instance assumes a
list length of 2^17 = 131072 entries): list number = index / 2^17, statusListIndex =
index mod 2^17, URL = base / purpose / list number. -/
def terseToEntry (base : String) (idx : Nat) (purpose : String) : Json :=
  .obj [("type", .str "BitstringStatusListEntry"),
        ("statusListCredential", .str (base ++ "/" ++ purpose ++ "/" ++ toString (idx / 131072))),
        ("statusListIndex", .num (idx % 131072)),
        ("statusPurpose", .str purpose)]

/-- C.2.1.3: Examples 27 and 28 from terseStatusListIndex 3851559041. -/
theorem status_examples :
    terseToEntry "https://sandbox.platform.veres.dev/statuses/z19rJ4oGrbFCqf3cNTVDHSbNd/status-lists"
      3851559041 "revocation" ==
    .obj [("type", .str "BitstringStatusListEntry"),
          ("statusListCredential", .str "https://sandbox.platform.veres.dev/statuses/z19rJ4oGrbFCqf3cNTVDHSbNd/status-lists/revocation/29385"),
          ("statusListIndex", .num 8321), ("statusPurpose", .str "revocation")] := by
  decide +kernel

/-! ## Data model of the example credentials (2.1, A.1, 1.4) -/

/-- Parse lines (`null` if not JSON). -/
def JL (ls : List String) : Json := (Json.parseLines ls).getD .null

/-- Examples 2, 4, 6, 9, 16, 25, 33 are conforming OpticalBarcodeCredentials as far as the
data-model rules of 2.1 / A.1 go. -/
theorem examples_obc_conforming :
    [ex2, ex4, ex6, ex9, ex16, ex25, ex33].all (fun e => obcConforming [] (JL e)) = true := by
  decide +kernel

/-- Example 9 (creation) and Example 25 (after decoding) are the same credential. -/
theorem ex9_eq_ex25 : JL ex9 == JL ex25 := by decide +kernel

/-- 2.1: a subject type that is not declared a subclass of MachineReadableInformation is not
usable; declared, it is. -/
theorem subclass_decl :
    obcConforming [] ((JL ex4).set "credentialSubject" (.obj [("type", .str "Pdf417BirthCert")]))
      = false ∧
    obcConforming [("Pdf417BirthCert", "MachineReadableInformation")]
      ((JL ex4).set "credentialSubject" (.obj [("type", .str "Pdf417BirthCert")])) = true := by
  decide +kernel

/-! ## 3.2.2 Decode, composed on the driver's license (with stand-ins) -/

/-- Stand-ins: CBOR-LD decompression maps the Example 22 bytes to the Example 25 credential;
proof verification is "verified iff opticalDataBytes are Example 8's"; the status steps return
the converted entry. -/
def verifyEnvDL : VerifyEnv AamvaData where
  extractPayload := fun _ => some (zza pdf21)
  isCborLd := fun b => b.take 3 == [0xD9, 0xCB, 0x1D]
  cborDecode := fun b => if b == (hexBytesL (Json.chunksBytes ex22Hex)).getD [] then some (JL ex25)
    else none
  plainDecode := fun _ => none
  verifyProof := fun vc d => createOpticalDataBytes Sha256.sha256 (aamvaType false) d
    ((vc.get? "credentialSubject").getD .null) == some ex8Bytes
  fromTerse := fun vc => match vc.get? "credentialStatus" with
    | some cs => match cs.getStr? "terseStatusListBaseUrl", cs.getInt? "terseStatusListIndex" with
      | some b, some i => some (terseToEntry b i.toNat "revocation")
      | _, _ => none
    | none => none
  validateStatus := fun e => e

/-- 3.2.2 on the test vector: verification succeeds and a status result is produced; after
tampering with the protected last name it fails. -/
theorem decode_dl :
    ((decodeOBC verifyEnvDL (aamvaType false) dl21).map (·.1)) = some true ∧
    ((decodeOBC verifyEnvDL (aamvaType false) dl21).map (fun r => r.2.isSome)) = some true ∧
    ((decodeOBC verifyEnvDL (aamvaType false)
      (dl21.map (fun p => if p.1 == "DCS" then ("DCS", "SMYTHE") else p))).map (·.1)) =
      some false := by
  decide +kernel

/-! ## 1.3 Code point order and UTF-8 byte order -/

/-- 1.3 Note: on sample strings (ASCII, Latin-1, BMP, astral), UTF-8 byte order agrees with
code point order. -/
theorem cp_vs_utf8 :
    let xs : List String := ["DAC", "DAD", "Z", "a", "é", "ü", "€", "\uFFFD", "𝄞", "DA"]
    xs.all (fun a => xs.all (fun b => cpLe a.toList b.toList == bytesLe (utf8 a) (utf8 b))) = true := by
  decide +kernel


/-- The UTF-8 encoding of a code point value (the body of `utf8Char`). -/
def utf8Nat (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

theorem utf8Char_eq (c : Char) : utf8Char c = utf8Nat c.toNat := rfl

theorem utf8Nat_lt (n m : Nat) (h : n < m) (xs ys : List Nat) :
    bytesLe (utf8Nat n ++ xs) (utf8Nat m ++ ys) = true := by
  unfold utf8Nat
  by_cases a1 : n < 0x80 <;> by_cases a2 : n < 0x800 <;> by_cases a3 : n < 0x10000 <;>
  by_cases b1 : m < 0x80 <;> by_cases b2 : m < 0x800 <;> by_cases b3 : m < 0x10000 <;>
  simp only [a1, a2, a3, b1, b2, b3, ite_true, ite_false, List.cons_append, List.nil_append,
    bytesLe] <;>
  first | omega | skip
  all_goals (repeat' (first | omega | rfl | split))

theorem utf8Nat_gt (n m : Nat) (h : m < n) (xs ys : List Nat) :
    bytesLe (utf8Nat n ++ xs) (utf8Nat m ++ ys) = false := by
  unfold utf8Nat
  by_cases a1 : n < 0x80 <;> by_cases a2 : n < 0x800 <;> by_cases a3 : n < 0x10000 <;>
  by_cases b1 : m < 0x80 <;> by_cases b2 : m < 0x800 <;> by_cases b3 : m < 0x10000 <;>
  simp only [a1, a2, a3, b1, b2, b3, ite_true, ite_false, List.cons_append, List.nil_append,
    bytesLe] <;>
  first | omega | skip
  all_goals (repeat' (first | omega | rfl | split))

theorem utf8Nat_ne_nil (n : Nat) (xs : List Nat) : bytesLe (utf8Nat n ++ xs) [] = false := by
  unfold utf8Nat
  split <;> (try split) <;> (try split) <;> simp [bytesLe]

theorem bytesLe_append_left (l x y : List Nat) : bytesLe (l ++ x) (l ++ y) = bytesLe x y := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [bytesLe, ih]

/-- 1.3 Note, in general: for every pair of strings, comparing the UTF-8 byte sequences gives the
same result as comparing the code point sequences (`cpLe`, "Unicode code point order"). -/
theorem cpLe_eq_bytesLe : ∀ (as bs : List Char),
    cpLe as bs = bytesLe (as.flatMap utf8Char) (bs.flatMap utf8Char)
  | [], bs => by simp [cpLe, bytesLe]
  | a :: as, [] => by simp [cpLe, utf8Char_eq, utf8Nat_ne_nil]
  | a :: as, b :: bs => by
      simp only [List.flatMap_cons, utf8Char_eq]
      rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
      · rw [utf8Nat_lt _ _ h]; simp [cpLe, h]
      · rw [h, bytesLe_append_left]; simp [cpLe, h, cpLe_eq_bytesLe as bs]
      · rw [utf8Nat_gt _ _ h]; simp [cpLe, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.ne_of_gt h]

/-- 1.3 Note: for UTF-8 strings, byte order is code point order (all strings). -/
theorem utf8_order (a b : String) : cpLe a.toList b.toList = bytesLe (utf8 a) (utf8 b) :=
  cpLe_eq_bytesLe a.toList b.toList


/-- UTF-8 decoding inverts encoding on sample strings (ASCII, Latin-1, BMP, astral) and rejects an
overlong form, a lone continuation byte and a surrogate. -/
theorem utf8_decode_samples :
    utf8DecodeChars (utf8 "VC1-R é€𝄞") = some "VC1-R é€𝄞".toList ∧
    utf8DecodeChars [0xC0, 0x80] = none ∧ utf8DecodeChars [0x80] = none ∧
    utf8DecodeChars [0xED, 0xA0, 0x80] = none := by
  decide +kernel

end Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes.Checks
