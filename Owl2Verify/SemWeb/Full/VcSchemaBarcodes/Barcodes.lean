import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Common
/-!
  Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes

  Verifiable Credential Barcodes v1.0, W3C Working Draft, 30 November 2026
  (https://www.w3.org/TR/2026/WD-vc-barcodes-1.0-20261130/).  A draft: "work in progress".

  Normative content, in document order: 1.3 Unicode code point order, 1.4 conformance,
  2.1 OpticalBarcodeCredential (subject type hierarchy, requirements on new subject types,
  protectedComponentIndex), 2.1.1 MachineReadableZone, 2.3 character encodings, 3.1.1 Encode
  VC to QR Code, 3.1.2 Decode QR Code to VC, 3.2.1 Encode OpticalBarcodeCredential, 3.2.2
  Decode OpticalBarcodeCredential, 3.2.3 ecdsa-xi-2023 (3.2.3.1 Add Proof, 3.2.3.2 Verify
  Proof, 3.2.3.3 Hashing, 3.2.3.4 Create opticalDataBytes with the MachineReadableZone
  extraction, 3.2.3.5 Proof Configuration), Appendix A (normative) AAMVA, Appendix B
  (informative) ISO driving licences.  Section 2.2 now only points to Bitstring Status List
  v1.1; section 4 (threat model) and Appendix C (test vectors) are non-normative; the test
  vectors are checked in `BarcodesChecks`.

  PARAMETERS (delegated): CBOR-LD encoding / decoding, the Bitstring Status List v1.1
  conversions between TerseBitstringStatusListEntry and BitstringStatusListEntry, the
  Bitstring Status List v1.0 Validate algorithm, RDF Dataset Canonicalization, the hash
  function (SHA-256 / SHA-384 by curve), ECDSA signing / verification, base58-btc Multibase,
  XML Schema dateTime, the AAMVA PDF417 file structure and the ISO 18013-2 data groups beyond
  what the document states, and where a barcode payload sits in the optical data.

  For the ecdsa-xi-2023 algorithms the base algorithms of "Data Integrity ECDSA Cryptosuites
  v1.0" (W3C Recommendation, 15 May 2025; saved copy) that the document modifies are written
  out step by step, with the replaced steps as the document states them.
-/

namespace Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes

open Owl2Verify.SemWeb.Full.VcSchemaBarcodes
open Json

/-! ## 1.3 Unicode code point order -/

/-- 1.3: "determining the order of two Unicode strings (A and B), using Unicode Codepoint
Collation ... which defines a total ordering of strings comparing code points": the
lexicographic order on code-point sequences (a proper prefix comes first). -/
def cpLe : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a.toNat < b.toNat then true
      else if a.toNat = b.toNat then cpLe as bs else false

/-- Insert into a list sorted by `cpLe`. -/
def cpInsert (s : String) : List String → List String
  | [] => [s]
  | t :: ts => if cpLe s.toList t.toList then s :: t :: ts else t :: cpInsert s ts

/-- Sort strings in Unicode code point order (insertion sort). -/
def cpSort : List String → List String
  | [] => []
  | s :: ss => cpInsert s (cpSort ss)

/-- 1.3 Note: "for UTF-8 encoded strings, comparing the byte sequences gives the same result as
code point order" — the byte-sequence order, for comparison on examples. -/
def bytesLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then bytesLe as bs else false

/-- Sorting keeps the elements. -/
theorem cpInsert_perm (s : String) (l : List String) : (cpInsert s l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp only [cpInsert]; split <;> simp [ih]

/-! ## 2.1 OpticalBarcodeCredential: subject types -/

/-- 2.1: the general type and the concrete subclasses named by the document, plus types
defined by other specifications ("Other specifications MAY define additional credentialSubject
types"). -/
inductive SubjectType where
  | machineReadableInformation
  | machineReadableZone
  | aamvaDriversLicenseScannableInformation
  | isoDrivingLicenceMachineReadableInformation
  | other (name : String)
  deriving DecidableEq, Repr

/-- The term of each type. -/
def SubjectType.name : SubjectType → String
  | .machineReadableInformation => "MachineReadableInformation"
  | .machineReadableZone => "MachineReadableZone"
  | .aamvaDriversLicenseScannableInformation => "AamvaDriversLicenseScannableInformation"
  | .isoDrivingLicenceMachineReadableInformation => "IsoDrivingLicenceMachineReadableInformation"
  | .other n => n

/-- Read a type term. -/
def SubjectType.ofName (n : String) : SubjectType :=
  if n == "MachineReadableInformation" then .machineReadableInformation
  else if n == "MachineReadableZone" then .machineReadableZone
  else if n == "AamvaDriversLicenseScannableInformation" then .aamvaDriversLicenseScannableInformation
  else if n == "IsoDrivingLicenceMachineReadableInformation" then
    .isoDrivingLicenceMachineReadableInformation
  else .other n

/-- A subclass declaration from another specification: (subclass, declared superclass). -/
abbrev SubclassDecl := String × String

/-- 2.1: "Every credentialSubject type used with an OpticalBarcodeCredential, whether defined by
this specification or by another, MUST be defined as a subclass of MachineReadableInformation."
The three types of this document are (2.1.1, A.1, B.1); another type must be declared so in
`decls`. -/
def subclassOfMRI (decls : List SubclassDecl) : SubjectType → Bool
  | .machineReadableInformation => false
  | .machineReadableZone => true
  | .aamvaDriversLicenseScannableInformation => true
  | .isoDrivingLicenceMachineReadableInformation => true
  | .other n => decls.contains (n, "MachineReadableInformation")

/-- 2.1: the `type` of a credentialSubject of an OpticalBarcodeCredential: some value is a
subclass of MachineReadableInformation; "The value MachineReadableInformation MAY be included
... alongside the more specific subclass value". -/
def subjectTypesOk (decls : List SubclassDecl) (cs : Json) : Bool :=
  let ts := cs.types.map SubjectType.ofName
  ts.any (subclassOfMRI decls) &&
  ts.all (fun t => t == .machineReadableInformation || subclassOfMRI decls t)

/-- 2.1: the specific subject type (the first value that is a subclass), used to select the
type-specific rules. -/
def specificType (decls : List SubclassDecl) (cs : Json) : Option SubjectType :=
  (cs.types.map SubjectType.ofName).find? (subclassOfMRI decls)

/-- 2.3 / 2.1 bullet 5: how CBOR-LD bytes are character-encoded for a barcode. -/
inductive CharEncoding where
  /-- 2.1.1: "base45-multibase with the string 'VC1-' prepended". -/
  | vc1Base45Multibase
  /-- A.1 / B.1: base64url, with an optional Multibase header (`u`). -/
  | base64url (multibaseHeader : Bool)
  /-- Defined by another specification. -/
  | other (encode : Bytes → String) (decode : String → Option Bytes)

/-- The protectedComponentIndex rules of a type (2.1 bullet 4): "the length of its bitstring,
the value of any padding bits, and the deterministic list of components to which its bits
refer". -/
structure PciRules where
  /-- Length of the bitstring. -/
  bitLength : Nat
  /-- Value of the padding bits ("MUST be set to 0" in 2.1, so always `false`). -/
  paddingBit : Bool
  /-- The deterministic list of components. -/
  components : List String

/-- 2.1: "A new credentialSubject type ... MUST define all of the following in order to be
usable with the algorithms in Section 3": the optical data it secures (the type `D`), the
component extraction rules, the ordering rules (default code point order), the
protectedComponentIndex rules if only a subset is signed, and the character encoding. -/
structure SubjectTypeDef (D : Type) where
  /-- The type term. -/
  name : String
  /-- Component extraction: optical data and the credentialSubject to the list of strings. -/
  extract : D → Json → Option (List String)
  /-- Ordering rules; `none` = "Unicode code point order is used". -/
  order : Option (List String → List String)
  /-- protectedComponentIndex rules, if only a subset is signed. -/
  pci : Option PciRules
  /-- Character encoding for barcodes. -/
  charEnc : CharEncoding

/-! ### protectedComponentIndex (2.1) -/

/-- 2.1: "The value of protectedComponentIndex is a multibase-base64url encoded bitstring":
the decoded bits, most significant bit of the first byte first (position 0). -/
def pciBits (pci : String) : Option (List Bool) := (mbB64uDecode pci).map bytesToBits

/-- 2.1: "Each bit in position i of the bitstring corresponds to the component at index i of the
deterministic list of components ... If the bit in position i is 1, the component in position i
... is protected": the protected components. -/
def protectedComponents (bits : List Bool) (comps : List String) : List String :=
  ((List.zip comps bits).filter (·.2)).map (·.1)

/-- 2.1: "Any trailing padding bits in the bitstring that do not correspond to a component MUST
be set to 0." -/
def paddingOk (bits : List Bool) (ncomp : Nat) : Bool := (bits.drop ncomp).all (· == false)

/-- 2.1 + the type's rules: the bitstring has the type's length and zero padding. -/
def pciWF (r : PciRules) (pci : String) : Bool :=
  match pciBits pci with
  | some bits => bits.length == r.bitLength && paddingOk bits r.components.length
  | none => false

/-! ## 2.1.1 MachineReadableZone and 2.3 encodings -/

/-- The "R" Multibase prefix for base45 (3.1.1 step 5). -/
def vc1Prefix : List Char := "VC1-R".toList

/-- 2.1.1: "It is REQUIRED that implementers re-encode CBOR-LD encoded MachineReadableZone
credentials as base45-multibase with the string 'VC1-' prepended": `VC1-` + `R` + base45
(RFC 9285, the Multibase base45 of header `R`). -/
def mrzEncode (cborld : Bytes) : List Char := vc1Prefix ++ b45Encode cborld

/-- 2.3 / 3.2.2 step 3: character-encode CBOR-LD bytes for a type. -/
def charEncode : CharEncoding → Bytes → List Char
  | .vc1Base45Multibase, b => mrzEncode b
  | .base64url true, b => 'u' :: b64uEncode b
  | .base64url false, b => b64uEncode b
  | .other enc _, b => (enc b).toList

/-- 3.2.2 step 3: "decoding vcbPayload from the character encoding associated with the
credential type and barcode format ..., removing any multibase header if one is present". -/
def charDecode : CharEncoding → List Char → Option Bytes
  | .vc1Base45Multibase, cs =>
      if cs.take 5 == vc1Prefix then b45Decode (cs.drop 5) else none
  | .base64url true, 'u' :: cs => b64uDecode cs
  | .base64url true, _ => none
  | .base64url false, cs => b64uDecode cs
  | .other _ dec, cs => dec (String.ofList cs)

/-- base45 value / character round trip, checked over the whole alphabet. -/
theorem b45Val_b45Char : ∀ v, v < 45 → b45Val (b45Char v) = some v := by
  intro v hv
  have : ∀ w : Fin 45, b45Val (b45Char w.val) = some w.val := by decide
  exact this ⟨v, hv⟩

/-- RFC 9285 decoding inverts encoding on bytes (each below 256). -/
theorem b45Decode_b45Encode : ∀ bs : Bytes, (∀ b ∈ bs, b < 256) →
    b45Decode (b45Encode bs) = some bs
  | [], _ => rfl
  | [a], h => by
      have ha : a < 256 := h a (by simp)
      simp only [b45Encode, b45Decode]
      rw [b45Val_b45Char _ (Nat.mod_lt _ (by decide)), b45Val_b45Char _ (by omega)]
      simp only
      have : a % 45 + a / 45 * 45 = a := by omega
      rw [this]; simp; omega
  | a :: b :: rest, h => by
      have ha : a < 256 := h a (by simp)
      have hb : b < 256 := h b (by simp)
      have hr : ∀ x ∈ rest, x < 256 := fun x hx => h x (by simp [hx])
      simp only [b45Encode, b45Decode]
      rw [b45Val_b45Char _ (Nat.mod_lt _ (by decide)), b45Val_b45Char _ (Nat.mod_lt _ (by decide)),
        b45Val_b45Char _ (by omega), b45Decode_b45Encode rest hr]
      simp only
      have e : (a * 256 + b) % 45 + (a * 256 + b) / 45 % 45 * 45 + (a * 256 + b) / 2025 * 2025
          = a * 256 + b := by omega
      rw [e]
      have h1 : a * 256 + b ≤ 65535 := by omega
      have h2 : (a * 256 + b) / 256 = a := by omega
      have h3 : (a * 256 + b) % 256 = b := by omega
      simp [h1, h2, h3]

/-! ## 3.1 General algorithms -/

/-- CBOR-LD (delegated): the JSON-LD to CBOR-LD Encoding Algorithm and the CBOR-LD to JSON-LD
Decoding Algorithm. -/
structure CborLd where
  /-- Encode `inputDocument` with a type table and registry entry id; `none` = encoding error. -/
  encode : Json → Json → Nat → Option Bytes
  /-- Decode; `none` = decoding error. -/
  decode : Bytes → Option Json

/-- 3.1.1 inputs: "a set of options (map options)" with `typeTable` and `registryEntryId`. -/
structure QrOptions where
  typeTable : Json
  registryEntryId : Nat

/-- 3.1.1 Encode VC to QR Code, steps 1-6, with the base encoding of step 4 as a parameter
`baseEncode` ("the Base Encoding algorithm, passing cborldDocument as bytes, the integer 45 as
targetBase, and 0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./: as the baseAlphabet"). -/
def encodeQrWith (baseEncode : Bytes → List Char) (cbor : CborLd) (inputDocument : Json)
    (options : QrOptions) : Except String String :=
  -- steps 1, 2
  let typeTable := options.typeTable
  let registryEntryId := options.registryEntryId
  -- step 3
  match cbor.encode inputDocument typeTable registryEntryId with
  | none => .error "CBOR-LD encoding error"
  | some cborldDocument =>
      -- step 4
      let base45Value := baseEncode cborldDocument
      -- steps 5, 6
      .ok (String.ofList ("VC1-".toList ++ ['R'] ++ base45Value))

/-- 3.1.1 as written: step 4 is the Controlled Identifiers v1.0 "Base Encoding" algorithm
(section 3.1 of that document, a big-integer base conversion), with base 45. -/
def encodeQr (cbor : CborLd) (d : Json) (o : QrOptions) : Except String String :=
  encodeQrWith (fun b => cidBaseEncode b 45 b45Alphabet) cbor d o

/-- 3.1.1 with the base45 of RFC 9285 (the Multibase `R` encoding, which the test vectors use;
see Observations). -/
def encodeQrRfc9285 (cbor : CborLd) (d : Json) (o : QrOptions) : Except String String :=
  encodeQrWith b45Encode cbor d o

/-- 3.1.2 Decode QR Code to VC, steps 1-5, with the base decoding of step 3 as a parameter.
Step 3 states no error; a base-decoding failure is reported as an error here. -/
def decodeQrWith (baseDecode : List Char → Option Bytes) (cbor : CborLd) (inputDocument : String) :
    Except String Json :=
  let cs := inputDocument.toList
  -- step 1
  if cs.take 5 != "VC1-R".toList then .error "input does not start with VC1-R" else
  -- step 2
  let base45Value := cs.drop 5
  -- step 3
  match baseDecode base45Value with
  | none => .error "base decoding failed"
  | some cborldDocument =>
      -- step 4
      match cbor.decode cborldDocument with
      | none => .error "CBOR-LD decoding error"
      -- step 5
      | some jsonldDocument => .ok jsonldDocument

/-- 3.1.2 as written (CID 1.0 Base Decoding, base 45). -/
def decodeQr (cbor : CborLd) (s : String) : Except String Json :=
  decodeQrWith (fun cs => cidBaseDecode cs 45 b45Alphabet) cbor s

/-- 3.1.2 with RFC 9285 base45. -/
def decodeQrRfc9285 (cbor : CborLd) (s : String) : Except String Json :=
  decodeQrWith b45Decode cbor s

/-- Decoding inverts encoding (RFC 9285 reading) whenever CBOR-LD decoding inverts CBOR-LD
encoding and the encoder outputs bytes. -/
theorem decode_encode_rfc9285 (cbor : CborLd) (d : Json) (o : QrOptions) (bs : Bytes)
    (henc : cbor.encode d o.typeTable o.registryEntryId = some bs)
    (hbytes : ∀ b ∈ bs, b < 256) (hdec : cbor.decode bs = some d) (s : String)
    (hs : encodeQrRfc9285 cbor d o = .ok s) :
    decodeQrRfc9285 cbor s = .ok d := by
  simp only [encodeQrRfc9285, encodeQrWith, henc] at hs
  cases hs
  simp only [decodeQrRfc9285, decodeQrWith, String.toList_ofList]
  have h1 : ("VC1-".toList ++ ['R'] ++ b45Encode bs).take 5 = "VC1-R".toList := by
    simp
  have h2 : ("VC1-".toList ++ ['R'] ++ b45Encode bs).drop 5 = b45Encode bs := by
    simp
  rw [h1, h2, b45Decode_b45Encode bs hbytes]
  simp [hdec]

/-! ### UTF-8 of the QR text (3.1.1 / 3.1.2: "it MUST use UTF-8 encoding") -/

/-- UTF-8 decoding (RFC 3629): well-formed, shortest-form sequences of Unicode scalar values;
`none` on any other byte sequence. -/
def utf8DecodeChars : Bytes → Option (List Char)
  | [] => some []
  | b :: rest =>
      if b < 0x80 then (utf8DecodeChars rest).map (Char.ofNat b :: ·)
      else match rest with
        | c1 :: r1 =>
            if 0xC2 ≤ b ∧ b < 0xE0 ∧ 0x80 ≤ c1 ∧ c1 < 0xC0 then
              (utf8DecodeChars r1).map (Char.ofNat ((b - 0xC0) * 64 + (c1 - 0x80)) :: ·)
            else match r1 with
              | c2 :: r2 =>
                  if 0xE0 ≤ b ∧ b < 0xF0 ∧ 0x80 ≤ c1 ∧ c1 < 0xC0 ∧ 0x80 ≤ c2 ∧ c2 < 0xC0 then
                    let n := (b - 0xE0) * 4096 + (c1 - 0x80) * 64 + (c2 - 0x80)
                    if 0x800 ≤ n ∧ (n < 0xD800 ∨ 0xDFFF < n) then
                      (utf8DecodeChars r2).map (Char.ofNat n :: ·)
                    else none
                  else match r2 with
                    | c3 :: r3 =>
                        if 0xF0 ≤ b ∧ b < 0xF5 ∧ 0x80 ≤ c1 ∧ c1 < 0xC0 ∧ 0x80 ≤ c2 ∧ c2 < 0xC0 ∧
                            0x80 ≤ c3 ∧ c3 < 0xC0 then
                          let n := (b - 0xF0) * 262144 + (c1 - 0x80) * 4096 + (c2 - 0x80) * 64 +
                            (c3 - 0x80)
                          if 0x10000 ≤ n ∧ n < 0x110000 then
                            (utf8DecodeChars r3).map (Char.ofNat n :: ·)
                          else none
                        else none
                    | [] => none
              | [] => none
        | [] => none

/-- 3.1.1 "Whenever this algorithm encodes strings, it MUST use UTF-8 encoding": the bytes handed
to the QR Code library are the UTF-8 encoding of `qrCodeText`. -/
def encodeQrBytes (cbor : CborLd) (d : Json) (o : QrOptions) : Except String Bytes :=
  (encodeQrRfc9285 cbor d o).map utf8

/-- 3.1.2: the text is read from the bytes of the QR Code with UTF-8 decoding. -/
def decodeQrBytes (cbor : CborLd) (bs : Bytes) : Except String Json :=
  match utf8DecodeChars bs with
  | none => .error "not UTF-8"
  | some cs => decodeQrRfc9285 cbor (String.ofList cs)

theorem utf8Decode_ascii : ∀ cs : List Char, (∀ c ∈ cs, c.toNat < 128) →
    utf8DecodeChars (cs.flatMap utf8Char) = some cs
  | [], _ => rfl
  | c :: cs, h => by
      have hc : c.toNat < 128 := h c (by simp)
      have hu : utf8Char c = [c.toNat] := by simp [utf8Char, hc]
      have ih := utf8Decode_ascii cs (fun d hd => h d (by simp [hd]))
      simp only [List.flatMap_cons, hu, List.singleton_append]
      rw [utf8DecodeChars.eq_def]
      simp [hc, ih]

theorem b45Char_ascii (v : Nat) : (b45Char v).toNat < 128 := by
  by_cases h : v < 45
  · revert v; decide
  · have : b45Alphabet.length ≤ v := by simp [b45Alphabet]; omega
    simp [b45Char, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

theorem b45Encode_ascii : ∀ bs : Bytes, ∀ c ∈ b45Encode bs, c.toNat < 128
  | [], c, h => by simp [b45Encode] at h
  | [a], c, h => by
      simp only [b45Encode, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact b45Char_ascii _
  | a :: b :: rest, c, h => by
      simp only [b45Encode, List.mem_cons] at h
      rcases h with rfl | rfl | rfl | h
      · exact b45Char_ascii _
      · exact b45Char_ascii _
      · exact b45Char_ascii _
      · exact b45Encode_ascii rest c h

/-- With UTF-8 on both sides the round trip still holds: the QR text is ASCII (`VC1-R` and the
base45 alphabet). -/
theorem decodeQrBytes_encodeQrBytes (cbor : CborLd) (d : Json) (o : QrOptions) (bs : Bytes)
    (henc : cbor.encode d o.typeTable o.registryEntryId = some bs)
    (hbytes : ∀ b ∈ bs, b < 256) (hdec : cbor.decode bs = some d) (q : Bytes)
    (hq : encodeQrBytes cbor d o = .ok q) :
    decodeQrBytes cbor q = .ok d := by
  have hs : ∃ s, encodeQrRfc9285 cbor d o = .ok s ∧ q = utf8 s := by
    simp only [encodeQrBytes] at hq
    cases h : encodeQrRfc9285 cbor d o with
    | error e => simp [h, Except.map] at hq
    | ok s => exact ⟨s, rfl, by simpa [h, Except.map] using hq.symm⟩
  obtain ⟨s, hs, rfl⟩ := hs
  have hasc : ∀ c ∈ s.toList, c.toNat < 128 := by
    simp only [encodeQrRfc9285, encodeQrWith, henc] at hs
    cases hs
    have hv : ∀ c ∈ "VC1-".toList ++ ['R'], c.toNat < 128 := by decide
    intro c hc
    simp only [String.toList_ofList, List.mem_append] at hc
    rcases hc with hc | hc
    · exact hv c (List.mem_append.mpr hc)
    · exact b45Encode_ascii bs c hc
  simp only [decodeQrBytes, utf8, utf8Decode_ascii _ hasc]
  simpa using decode_encode_rfc9285 cbor d o bs henc hbytes hdec s hs


/-! ## 3.2.3 ecdsa-xi-2023 -/

/-- The cryptographic and canonicalization primitives (delegated). -/
structure Crypto where
  /-- RDF Dataset Canonicalization of a JSON-LD document, serialized (ECDSA 3.2.3 step 2,
  3.2.5 step 5), as UTF-8 bytes. -/
  canonicalize : Json → Bytes
  /-- The hash function "appropriate in security level to the curve" (SHA-256 for P-256,
  SHA-384 for P-384). -/
  hash : Bytes → Bytes
  /-- ECDSA signature with the key of `options.verificationMethod` (ECDSA 3.2.6). -/
  sign : Json → Bytes → Bytes
  /-- ECDSA verification (ECDSA 3.2.7): hash data, proof bytes, proof configuration. -/
  verifySig : Bytes → Bytes → Json → Bool
  /-- base58-btc Multibase encoding / decoding of the proof value. -/
  mb58Encode : Bytes → String
  mb58Decode : String → Option Bytes
  /-- [XMLSCHEMA11-2] dateTime validity. -/
  isDateTime : String → Bool

/-- Errors raised by the cryptosuite algorithms. -/
inductive SuiteError where
  | PROOF_TRANSFORMATION_ERROR
  | PROOF_GENERATION_ERROR
  | INVALID_PROOF_CONFIGURATION
  | MALFORMED_PROOF_ERROR
  deriving DecidableEq, Repr

/-- ECDSA 3.2.3 Transformation (ecdsa-rdfc-2019), used unchanged by ecdsa-xi-2023 (3.2.3.1,
3.2.3.2).  Step 1 as written: "If options.type is not set to the string DataIntegrityProof and
options.cryptosuite is not set to the string ecdsa-rdfc-2019, an error MUST be raised". -/
def transform (c : Crypto) (unsecuredDocument options : Json) : Except SuiteError Bytes :=
  if options.getStr? "type" != some "DataIntegrityProof" &&
     options.getStr? "cryptosuite" != some "ecdsa-rdfc-2019" then
    .error .PROOF_TRANSFORMATION_ERROR
  else .ok (c.canonicalize unsecuredDocument)

/-- 3.2.3.3 Hashing (ecdsa-xi-2023): the ecdsa-rdfc-2019 hashing (ECDSA 3.2.4) "with step 3
replaced with the following two steps":
1. transformedDocumentHash := hash(transformedDocument);
2. proofConfigHash := hash(canonicalProofConfig);
3'. "Let opticalDataHash be the result of applying the same hash algorithm that was applied to
   hashData to the opticalDataBytes value";
3''. "Let hashData be the result of joining proofConfigHash (the first hash),
   transformedDocumentHash (the second hash), and opticalDataHash (the third hash)"
   (joining read as byte concatenation);
4. return hashData. -/
def hashingXi (c : Crypto) (transformedDocument canonicalProofConfig opticalDataBytes : Bytes) :
    Bytes :=
  let transformedDocumentHash := c.hash transformedDocument
  let proofConfigHash := c.hash canonicalProofConfig
  let opticalDataHash := c.hash opticalDataBytes
  proofConfigHash ++ transformedDocumentHash ++ opticalDataHash

/-- The hash data binds the optical data: for fixed document and configuration, equal hash
data means equal optical data hashes (Design goal "Integrity"). -/
theorem hashingXi_binds_optical (c : Crypto) (t p o₁ o₂ : Bytes)
    (h : hashingXi c t p o₁ = hashingXi c t p o₂) : c.hash o₁ = c.hash o₂ := by
  simp only [hashingXi] at h
  exact List.append_cancel_left h

/-- 3.2.3.5 Proof Configuration (ecdsa-xi-2023) AS WRITTEN: the ecdsa-rdfc-2019 proof
configuration (ECDSA 3.2.5, steps 1-6 of the Recommendation) "with step 4 replaced":
1. proofConfig := clone of options;
2. "If proofConfig.type is not set to DataIntegrityProof and/or proofConfig.cryptosuite is not
   set to ecdsa-rdfc-2019, an error MUST be raised" (and/or read as or);
3. created, if set, must be a dateTime;
4. (replaced) "If options.type is not set to DataIntegrityProof and proofConfig.cryptosuite is
   not set to ecdsa-xi-2023, an INVALID_PROOF_CONFIGURATION error MUST be raised" — this
   replaces the Recommendation's step 4 "Set proofConfig.@context to
   unsecuredDocument.@context";
5. canonicalProofConfig := canonicalization of proofConfig;
6. return it. -/
def proofConfigXiLiteral (c : Crypto) (options _unsecuredDocument : Json) :
    Except SuiteError Bytes :=
  let proofConfig := options
  if proofConfig.getStr? "type" != some "DataIntegrityProof" ||
     proofConfig.getStr? "cryptosuite" != some "ecdsa-rdfc-2019" then
    .error .PROOF_GENERATION_ERROR
  else if (match proofConfig.getStr? "created" with
           | some t => !(c.isDateTime t)
           | none => false) then
    .error .PROOF_GENERATION_ERROR
  else if options.getStr? "type" != some "DataIntegrityProof" &&
          proofConfig.getStr? "cryptosuite" != some "ecdsa-xi-2023" then
    .error .INVALID_PROOF_CONFIGURATION
  else .ok (c.canonicalize proofConfig)

/-- Observation (possible defect): with the step numbering of the ECDSA Recommendation, the
literal ecdsa-xi-2023 proof configuration rejects every proof configuration whose cryptosuite
is ecdsa-xi-2023 (step 2 still demands ecdsa-rdfc-2019). -/
theorem proofConfigXiLiteral_rejects_xi (c : Crypto) (o d : Json)
    (h : o.getStr? "cryptosuite" = some "ecdsa-xi-2023") :
    proofConfigXiLiteral c o d = .error .PROOF_GENERATION_ERROR := by
  simp [proofConfigXiLiteral, h]

/-- 3.2.3.5 in the evidently intended reading: the ecdsa-rdfc-2019 steps with the cryptosuite
check of step 2 replaced by ecdsa-xi-2023 (using "or") and the `@context` step kept. -/
def proofConfigXi (c : Crypto) (options unsecuredDocument : Json) : Except SuiteError Bytes :=
  let proofConfig := options
  if proofConfig.getStr? "type" != some "DataIntegrityProof" ||
     proofConfig.getStr? "cryptosuite" != some "ecdsa-xi-2023" then
    .error .INVALID_PROOF_CONFIGURATION
  else if (match proofConfig.getStr? "created" with
           | some t => !(c.isDateTime t)
           | none => false) then
    .error .PROOF_GENERATION_ERROR
  else
    let proofConfig := match unsecuredDocument.get? "@context" with
      | some ctx => proofConfig.set "@context" ctx
      | none => proofConfig
    .ok (c.canonicalize proofConfig)

/-- The replaced step 4 with "and" only rejects when both the type and the cryptosuite are
wrong: a configuration of the wrong type with the right cryptosuite passes that step. -/
theorem replaced_step_and_weak :
    (let o : Json := .obj [("type", .str "SomethingElse"), ("cryptosuite", .str "ecdsa-xi-2023")]
     (o.getStr? "type" != some "DataIntegrityProof" &&
      o.getStr? "cryptosuite" != some "ecdsa-xi-2023")) = false := by
  decide

/-- The cryptographic suite specific algorithms that 3.2.3.1 hands to Data Integrity 4.1 Add Proof:
"the cryptographic suite specific transformation algorithm is defined in the Transformation
(ecdsa-rdfc-2019) section ..., the hashing algorithm is defined in Section 3.2.3.3 ..., and the
proof serialization algorithm is defined in the Proof Serialization (ecdsa-rdfc-2019) section". -/
structure DiAddSuite where
  /-- proof configuration (3.2.3.5 / ECDSA 3.2.5): options, unsecured document → canonical
  proof configuration -/
  proofConfig : Json → Json → Except SuiteError Bytes
  /-- transformation: unsecured document, options → transformed data -/
  transformation : Json → Json → Except SuiteError Bytes
  /-- hashing: transformed data, canonical proof configuration → hash data -/
  hashing : Bytes → Bytes → Bytes
  /-- proof serialization: options, hash data → proof bytes -/
  serialization : Json → Bytes → Bytes

/-- The Data Integrity [VC-DATA-INTEGRITY] 4.1 "Add Proof" algorithm, which this document calls
and does not state (delegated): unsecured document and options in, secured document out. -/
abbrev DiAddProof := DiAddSuite → Json → Json → Except SuiteError Json

/-- A reference instance of Data Integrity 4.1 Add Proof, following the steps of ECDSA 3.2.1 (the
saved text): clone options, proof configuration, transformation, hashing, serialization,
base58-btc `proofValue`, attach the proof. -/
def diAddProofRef (c : Crypto) : DiAddProof := fun s unsecuredDocument options =>
  let proof := options
  match s.proofConfig options unsecuredDocument with
  | .error e => .error e
  | .ok canonicalProofConfig =>
      match s.transformation unsecuredDocument options with
      | .error e => .error e
      | .ok transformedData =>
          let hashData := s.hashing transformedData canonicalProofConfig
          let proofBytes := s.serialization options hashData
          let proof := proof.set "proofValue" (.str (c.mb58Encode proofBytes))
          .ok (unsecuredDocument.set "proof" proof)

/-- 3.2.3.1 Add Proof (ecdsa-xi-2023): "the algorithm in Section 4.1: Add Proof in the Data
Integrity specification MUST be executed" (the argument `di`), with the ecdsa-rdfc-2019
transformation, the 3.2.3.3 hashing over `opticalDataBytes`, and the ecdsa-rdfc-2019 proof
serialization; `proofConfig` is the configuration algorithm used (literal or intended). -/
def addProofXiVia (c : Crypto) (di : DiAddProof)
    (proofConfig : Crypto → Json → Json → Except SuiteError Bytes)
    (unsecuredDocument options : Json) (opticalDataBytes : Bytes) : Except SuiteError Json :=
  di { proofConfig := proofConfig c
       transformation := transform c
       hashing := fun t p => hashingXi c t p opticalDataBytes
       serialization := fun o h => c.sign o h } unsecuredDocument options

/-- 3.2.3.1 with the reference instance of Data Integrity 4.1. -/
def addProofXi (c : Crypto)
    (proofConfig : Crypto → Json → Json → Except SuiteError Bytes)
    (unsecuredDocument options : Json) (opticalDataBytes : Bytes) : Except SuiteError Json :=
  addProofXiVia c (diAddProofRef c) proofConfig unsecuredDocument options opticalDataBytes

/-- Observation: as written, Add Proof (ecdsa-xi-2023) can never produce an ecdsa-xi-2023
proof (the literal proof configuration rejects it). -/
theorem addProofXi_literal_fails (c : Crypto) (d o : Json) (odb : Bytes)
    (h : o.getStr? "cryptosuite" = some "ecdsa-xi-2023") :
    addProofXi c proofConfigXiLiteral d o odb = .error .PROOF_GENERATION_ERROR := by
  simp [addProofXi, addProofXiVia, diAddProofRef, proofConfigXiLiteral_rejects_xi c o d h]

/-- The cryptographic suite specific algorithms that 3.2.3.2 hands to Data Integrity 4.2 Verify
Proof: ecdsa-rdfc-2019 transformation, 3.2.3.3 hashing, ecdsa-rdfc-2019 proof verification. -/
structure DiVerifySuite where
  /-- transformation: unsecured document, proof options → transformed data -/
  transformation : Json → Json → Except SuiteError Bytes
  /-- hashing: unsecured document, proof configuration, transformed data → hash data -/
  hashing : Json → Json → Bytes → Bytes
  /-- proof verification: hash data, proof bytes, proof configuration → verified -/
  verification : Bytes → Bytes → Json → Bool

/-- The Data Integrity 4.2 "Verify Proof" algorithm (delegated): secured document in,
`verified` out. -/
abbrev DiVerifyProof := DiVerifySuite → Json → Except SuiteError Bool

/-- A reference instance of Data Integrity 4.2 Verify Proof following the steps of ECDSA 3.2.2:
unsecured document, proof configuration, proof bytes, transformation, hashing, verification. -/
def diVerifyProofRef (c : Crypto) : DiVerifyProof := fun s securedDocument =>
  match securedDocument.get? "proof" with
  | none => .error .MALFORMED_PROOF_ERROR
  | some proof =>
      let unsecuredDocument := securedDocument.erase "proof"
      let proofConfig := proof.erase "proofValue"
      match proof.getStr? "proofValue" >>= c.mb58Decode with
      | none => .error .MALFORMED_PROOF_ERROR
      | some proofBytes =>
          match s.transformation unsecuredDocument proofConfig with
          | .error e => .error e
          | .ok transformedData =>
              let hashData := s.hashing unsecuredDocument proofConfig transformedData
              .ok (s.verification hashData proofBytes proofConfig)

/-- 3.2.3.2 Verify Proof (ecdsa-xi-2023): "the algorithm in Section 4.2: Verify Proof in the Data
Integrity specification MUST be executed" (the argument `di`) with the ecdsa-rdfc-2019
transformation, the 3.2.3.3 hashing and the ecdsa-rdfc-2019 proof verification.  ECDSA 3.2.2
step 5 passes the (uncanonicalized) proof configuration to hashing; here it is canonicalized
with `@context` set, as the proof configuration algorithm does (modelling choice). -/
def verifyProofXiVia (c : Crypto) (di : DiVerifyProof) (securedDocument : Json)
    (opticalDataBytes : Bytes) : Except SuiteError Bool :=
  di { transformation := transform c
       hashing := fun unsecuredDocument proofConfig transformedData =>
         let pc := match unsecuredDocument.get? "@context" with
           | some ctx => proofConfig.set "@context" ctx
           | none => proofConfig
         hashingXi c transformedData (c.canonicalize pc) opticalDataBytes
       verification := c.verifySig } securedDocument

/-- 3.2.3.2 with the reference instance of Data Integrity 4.2. -/
def verifyProofXi (c : Crypto) (securedDocument : Json) (opticalDataBytes : Bytes) :
    Except SuiteError Bool :=
  verifyProofXiVia c (diVerifyProofRef c) securedDocument opticalDataBytes

/-! ## 3.2.3.4 Create opticalDataBytes -/

/-- 3.2.3.4 step 2 "applying a join operation to create a single string from the array": the
separator is not stated; the test vectors (Examples 8, 15) join with the empty string, each
component already ending in a newline. -/
def joinStrings (xs : List String) : String := String.join xs

/-- 3.2.3.4 Create opticalDataBytes, steps 1-3, for a subject type definition:
1. "Set dataToCanonicalize to the result of extracting the protected components of opticalData
   as an array of strings, according to the component extraction rules associated with the type
   of credentialSubject";
2. "sorting dataToCanonicalize into a deterministic list, using the ordering rules associated
   with the type of credentialSubject, and then applying a join operation ... If the type of
   credentialSubject does not define ordering rules, sort dataToCanonicalize in Unicode code
   point order";
3. "Hash canonicalizedData and return the result" (the hash, and UTF-8 for the string, are
   parameters / modelling choices: the text names neither; the test vectors use SHA-256). -/
def createOpticalDataBytes {D : Type} (hash : Bytes → Bytes) (t : SubjectTypeDef D)
    (opticalData : D) (credentialSubject : Json) : Option Bytes :=
  match t.extract opticalData credentialSubject with
  | none => none
  | some dataToCanonicalize =>
      let sorted := match t.order with
        | some ord => ord dataToCanonicalize
        | none => cpSort dataToCanonicalize
      let canonicalizedData := joinStrings sorted
      some (hash (utf8 canonicalizedData))

/-- The canonicalized string of 3.2.3.4 step 2 (before hashing), for checks. -/
def canonicalizedData {D : Type} (t : SubjectTypeDef D) (opticalData : D) (cs : Json) :
    Option String :=
  (t.extract opticalData cs).map (fun d => joinStrings (match t.order with
    | some ord => ord d
    | none => cpSort d))

/-- Component extraction: MachineReadableZone.  "opticalData is the data in the
machine-readable zone" (a list of lines):
1. dataToCanonicalize := [];
2. for each line: mrzLine := the line; "Append a newline character to the end of mrzLine and
   append mrzLine to dataToCanonicalize";
3. return it.  All lines are secured; no protectedComponentIndex. -/
def mrzExtract (lines : List String) (_cs : Json) : Option (List String) :=
  some (lines.map (fun l => l ++ "\n"))

/-- 2.1.1 + Component extraction: the MachineReadableZone type definition: ordering = "the
order in which the lines appear on the credential" (identity), no protectedComponentIndex,
VC1- base45-multibase encoding. -/
def mrzType : SubjectTypeDef (List String) where
  name := "MachineReadableZone"
  extract := mrzExtract
  order := some id
  pci := none
  charEnc := .vc1Base45Multibase

/-! ## 3.2.1 / 3.2.2 Encode and decode an OpticalBarcodeCredential -/

/-- Delegated pieces of 3.2.1. -/
structure IssueEnv (D : Type) where
  /-- Bitstring Status List v1.1: BitstringStatusListEntry to TerseBitstringStatusListEntry. -/
  toTerse : Json → Option Json
  /-- 3.2.1 step 6: CBOR-LD encoding. -/
  cborEncode : Json → Option Bytes
  /-- 3.2.1 step 6: add the encoded payload to "the designated area of the opticalData in
  accordance with the processing rules for the desired value of credentialSubject.type". -/
  embed : D → List Char → D

/-- The `@context` and `type` of an OpticalBarcodeCredential (from the examples; the document
does not list them in prose). -/
def obcSkeleton (issuerUrl : String) (credentialSubject : Json) : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/credentials/v2",
                          .str "https://w3id.org/vc-barcodes/v1"]),
        ("type", .arr [.str "VerifiableCredential", .str "OpticalBarcodeCredential"]),
        ("credentialSubject", credentialSubject),
        ("issuer", .str issuerUrl)]

/-- 3.2.1 Encode OpticalBarcodeCredential, steps 1-6.  The credentialSubject (type and, if
used, protectedComponentIndex) is an input: the steps do not say where it comes from.  `sign`
is 3.2.3.1 applied to the optical data. -/
def encodeOBC {D : Type} (env : IssueEnv D) (t : SubjectTypeDef D)
    (sign : D → Json → Option Json)
    (opticalData : D) (issuerUrl : String) (credentialSubject : Json)
    (statusListEntry : Option Json) : Option D :=
  -- steps 1-3
  let unsigned := obcSkeleton issuerUrl credentialSubject
  -- step 4
  let unsigned? : Option Json := match statusListEntry with
    | none => some unsigned
    | some e => (env.toTerse e).map (fun terse => unsigned.set "credentialStatus" terse)
  match unsigned? with
  | none => none
  | some unsignedCredential =>
      -- step 5
      match sign opticalData unsignedCredential with
      | none => none
      | some signedCredential =>
          -- step 6
          (env.cborEncode signedCredential).map
            (fun b => env.embed opticalData (charEncode t.charEnc b))

/-- Delegated pieces of 3.2.2. -/
structure VerifyEnv (D : Type) where
  /-- Step 2: the payload in the designated area of the optical data. -/
  extractPayload : D → Option (List Char)
  /-- Step 4: "if the payload is CBOR-LD compressed". -/
  isCborLd : Bytes → Bool
  /-- Step 4: CBOR-LD decompression. -/
  cborDecode : Bytes → Option Json
  /-- Step 4: "otherwise, set credential to the OpticalBarcodeCredential expressed by
  cborldBytes". -/
  plainDecode : Bytes → Option Json
  /-- Step 5: 3.2.3.2 applied to the credential and optical data. -/
  verifyProof : Json → D → Bool
  /-- Step 6.1: Bitstring Status List v1.1, TerseBitstringStatusListEntry to
  BitstringStatusListEntry. -/
  fromTerse : Json → Option Json
  /-- Step 6.2: Bitstring Status List v1.0 Validate Algorithm (result abstracted as JSON). -/
  validateStatus : Json → Json

/-- 3.2.2 Decode OpticalBarcodeCredential, steps 1-7: returns
`(verificationResult, statusResult)`, `statusResult = none` standing for null. -/
def decodeOBC {D : Type} (env : VerifyEnv D) (t : SubjectTypeDef D) (opticalData : D) :
    Option (Bool × Option Json) :=
  -- steps 1, 2
  match env.extractPayload opticalData with
  | none => none
  | some vcbPayload =>
      -- step 3
      match charDecode t.charEnc vcbPayload with
      | none => none
      | some cborldBytes =>
          -- step 4
          let credential? := if env.isCborLd cborldBytes then env.cborDecode cborldBytes
                             else env.plainDecode cborldBytes
          match credential? with
          | none => none
          | some credential =>
              -- step 5
              let verificationResult := env.verifyProof credential opticalData
              -- step 6
              let statusResult : Option Json :=
                if credential.has "credentialStatus" then
                  (env.fromTerse credential).map env.validateStatus
                else none
              -- step 7
              some (verificationResult, statusResult)

/-! ## Appendix A: AAMVA Driver License and Identification Documents (normative) -/

/-- A PDF417 of an AAMVA card, as the list of its data elements (element ID, data); the file
structure itself is delegated to the AAMVA standard (a reference parser is in the checks). -/
abbrev AamvaData := List (String × String)

/-- A.1: "There are 22 mandatory fields in an AAMVA-compliant driver's license PDF417 ... The
deterministic list of components associated with this type is the list of these 22 element IDs
sorted according to Unicode code point order (i.e., ['DAC', 'DAD' ... 'DDG'])".  The document
gives only the ends of the list; the 22 IDs are taken from Example 7 (the AAMVA standard is
not available here). -/
def aamvaMandatory : List String :=
  ["DAC", "DAD", "DAG", "DAI", "DAJ", "DAK", "DAQ", "DAU", "DAY", "DBA", "DBB",
   "DBC", "DBD", "DCA", "DCB", "DCD", "DCF", "DCG", "DCS", "DDE", "DDF", "DDG"]

/-- A.1: the list has 22 IDs, starts with DAC, ends with DDG, and is in code point order. -/
theorem aamvaMandatory_facts :
    aamvaMandatory.length = 22 ∧ aamvaMandatory.head? = some "DAC" ∧
    aamvaMandatory.getLast? = some "DDG" ∧ cpSort aamvaMandatory = aamvaMandatory := by
  decide

/-- A.1 protectedComponentIndex rules: 24 bits, padding 0, components = the 22 mandatory element
IDs (an argument: the AAMVA standard defines them) "sorted according to Unicode code point
order". -/
def aamvaPciWith (ids : List String) : PciRules := ⟨24, false, cpSort ids⟩

/-- `aamvaPciWith` for the 22 IDs of Example 7. -/
def aamvaPci : PciRules := aamvaPciWith aamvaMandatory

/-- A.1: "protectedComponentIndex MUST be a three byte/24 bit value that is multibase-base64url
encoded for a total of 5 characters ... The last two bits in protectedComponentIndex are
padding bits and MUST be 0". -/
def aamvaPciWF (pci : String) : Bool := pci.length == 5 && pciWF aamvaPci pci

/-- Look up an element's data. -/
def aamvaField (d : AamvaData) (id : String) : Option String :=
  (d.find? (fun p => p.1 == id)).map (·.2)

/-- A.2 Component Extraction:
1. dataToCanonicalize := [];
2. "bitfieldDecoded to be first 22 bits of the length 24 bitstring resulting from decoding
   credentialSubject.protectedComponentIndex from multibase-base64url to binary";
3. fieldsAlphabetized := the 22 IDs in code point order;
4. for each bit with value 1 at index i: fieldName := fieldsAlphabetized[i]; fieldData := the
   data in the PDF417 for that field; append fieldName ++ fieldData ++ "\n";
5. return.  A missing protected field or a bad index is an extraction failure (`none`; the
   text gives no error rule). -/
def aamvaExtractWith (ids : List String) (d : AamvaData) (cs : Json) : Option (List String) :=
  match cs.getStr? "protectedComponentIndex" >>= pciBits with
  | none => none
  | some bits =>
      if bits.length != 24 then none else
      let bitfieldDecoded := bits.take 22
      let names := protectedComponents bitfieldDecoded (cpSort ids)
      names.mapM (fun n => (aamvaField d n).map (fun v => n ++ v ++ "\n"))

/-- A.2 for the 22 IDs of Example 7. -/
def aamvaExtract (d : AamvaData) (cs : Json) : Option (List String) :=
  aamvaExtractWith aamvaMandatory d cs

/-- A.1 / A.2: the AamvaDriversLicenseScannableInformation type definition: default code point
order, the 24-bit index, base64url encoding ("RECOMMENDED"; the Multibase header is optional
and fixed by the PDF417 field header specification, here a parameter). -/
def aamvaTypeWith (ids : List String) (multibaseHeader : Bool) : SubjectTypeDef AamvaData where
  name := "AamvaDriversLicenseScannableInformation"
  extract := aamvaExtractWith ids
  order := none
  pci := some (aamvaPciWith ids)
  charEnc := .base64url multibaseHeader

/-- The AAMVA type with the 22 IDs of Example 7. -/
def aamvaType (multibaseHeader : Bool) : SubjectTypeDef AamvaData :=
  aamvaTypeWith aamvaMandatory multibaseHeader

/-- `mapM` over `Option` respects pointwise equality. -/
theorem optMapM_congr {α β : Type} (f g : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
      rw [List.mapM_cons, List.mapM_cons, h x (by simp),
        optMapM_congr f g xs (fun y hy => h y (by simp [hy]))]

/-- Threat 6 (Unsigned-Field Substitution) made precise: changing the data of fields whose bit
is 0 does not change the extracted components, hence not opticalDataBytes. -/
theorem aamvaExtract_unprotected_irrelevant (d₁ d₂ : AamvaData) (cs : Json)
    (h : ∀ n, aamvaField d₁ n = aamvaField d₂ n ∨
      (∀ bits, cs.getStr? "protectedComponentIndex" >>= pciBits = some bits →
        n ∉ protectedComponents (bits.take 22) aamvaMandatory)) :
    aamvaExtract d₁ cs = aamvaExtract d₂ cs := by
  unfold aamvaExtract aamvaExtractWith
  rw [aamvaMandatory_facts.2.2.2]
  cases hb : (cs.getStr? "protectedComponentIndex" >>= pciBits) with
  | none => rfl
  | some bits =>
      simp only
      split
      · rfl
      · refine optMapM_congr _ _ _ (fun n hn => ?_)
        rcases h n with e | e
        · simp only [e]
        · exact absurd hn (e bits hb)

/-! ## Appendix B: ISO-Compliant Driving Licences (informative) -/

/-- B.1: ISO 18013-2 compact-encoded data: the contents of the data groups DG1-DG11 (bytes),
the data-group delimiting being delegated. -/
abbrev IsoData := List (String × Bytes)

/-- B.1: "['DG1', 'DG2' ... 'DG11']", ascending data group number. -/
def isoGroups : List String :=
  ["DG1", "DG2", "DG3", "DG4", "DG5", "DG6", "DG7", "DG8", "DG9", "DG10", "DG11"]

/-- B.1: two bytes / 16 bits, first 11 bits used, remaining bits padding 0. -/
def isoPci : PciRules := ⟨16, false, isoGroups⟩

/-- B.1: "a two byte/16 bit value that is multibase-base64url encoded for a total of 4
characters". -/
def isoPciWF (pci : String) : Bool := pci.length == 4 && pciWF isoPci pci

/-- B.2 Component Extraction: for each bit 1 at index i < 11: dataGroupName := DG(i+1);
dataGroupData := base64url of the contents of that group; append name ++ data ++ "\n". -/
def isoExtract (d : IsoData) (cs : Json) : Option (List String) :=
  match cs.getStr? "protectedComponentIndex" >>= pciBits with
  | none => none
  | some bits =>
      if bits.length != 16 then none else
      let names := protectedComponents (bits.take 11) isoGroups
      names.mapM (fun n => ((d.find? (fun p => p.1 == n)).map (·.2)).map
        (fun v => n ++ String.ofList (b64uEncode v) ++ "\n"))

/-- B.1 / B.2: the IsoDrivingLicenceMachineReadableInformation type ("ascending order of data
group number", which `isoExtract` already produces; no re-sorting). -/
def isoType (multibaseHeader : Bool) : SubjectTypeDef IsoData where
  name := "IsoDrivingLicenceMachineReadableInformation"
  extract := isoExtract
  order := some id
  pci := some isoPci
  charEnc := .base64url multibaseHeader

/-- B.1: "If the VCB is placed into one of the 11 Data Groups, the corresponding element of
protectedComponentIndex is set to 0." -/
def isoVcbGroupUnprotected (bits : List Bool) (vcbGroup : Nat) : Bool :=
  bits.getD (vcbGroup - 1) false == false

/-! ## 1.4 Conformance -/

/-- 1.4: "all relevant normative statements in Sections 2. Data Model and 3. Algorithms of
this document MUST be enforced" — the data-model checks for an OpticalBarcodeCredential:
type includes OpticalBarcodeCredential, the subject type is a subclass of
MachineReadableInformation (2.1), and the protectedComponentIndex rules of the known types
(2.1, A.1; B.1 is informative). -/
def obcConforming (decls : List SubclassDecl) (vc : Json) : Bool :=
  vc.hasType "OpticalBarcodeCredential" &&
  match vc.get? "credentialSubject" with
  | none => false
  | some cs =>
      subjectTypesOk decls cs &&
      match specificType decls cs with
      | some .aamvaDriversLicenseScannableInformation =>
          match cs.getStr? "protectedComponentIndex" with
          | some p => aamvaPciWF p
          | none => false
      | some .machineReadableZone => true
      | some .isoDrivingLicenceMachineReadableInformation =>
          match cs.getStr? "protectedComponentIndex" with
          | some p => isoPciWF p
          | none => false
      | some (.other _) => true
      | _ => false

end Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes
