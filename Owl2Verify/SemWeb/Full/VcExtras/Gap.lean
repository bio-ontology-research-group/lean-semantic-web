import Owl2Verify.SemWeb.Full.VcExtras.StatusList
import Owl2Verify.SemWeb.Full.VcExtras.DidResolution
import Owl2Verify.SemWeb.Full.VcExtras.DidHttp
import Owl2Verify.SemWeb.Full.VcExtras.JoseCose
/-!
  Owl2Verify.SemWeb.Full.VcExtras.Gap

  Items that depend on another standard, with that dependency as an explicit argument:
  the VC Data Model (conformance of a credential, validity periods), RFC 9457 / HTTP language
  negotiation (localised Problem Details), RFC 3987 (serialisation of DID parameter values),
  DID Core (conformant DID document representation), TLS (RFC 8446), and the "set" reading of
  the `proof` metadata property.
-/

namespace Owl2Verify.SemWeb.Full.VcExtras

open StatusList DidRes

/-- Bitstring Status List 2.1: "The entry MUST be expressed in a conforming verifiable
credential": `vcConforms` (the VC Data Model's conformance) is a parameter; every
`credentialStatus` entry of type `BitstringStatusListEntry` is conforming as in 2.1. -/
def StatusEntriesInConformingVc (vcConforms : Json → Prop) (isUrl : String → Bool)
    (cred : Json) : Prop :=
  vcConforms cred ∧ ∀ e ∈ credentialStatusEntries cred,
    e.types.contains "BitstringStatusListEntry" = true → EntryWF isUrl e

/-- Bitstring Status List 2.2: "The status list credential MUST be a conforming document" of
the VC Data Model (`vcConforms`, a parameter) and meets 2.2 (`ListCredentialWF`). -/
def ListCredentialConforming (vcConforms : Json → Prop) (mb : Multibase) (gz : Gzip)
    (j : Json) : Prop :=
  vcConforms j ∧ ListCredentialWF mb gz j

/-- Bitstring Status List 2.2 `validFrom` / `validUntil` (VC Data Model 4.6): each value that is
present is a `dateTimeStamp` of the VC Data Model; `dateTimeStamp` is a parameter. -/
def ListCredentialDatesOk (dateTimeStamp : String → Bool) (l : ListCredential) : Prop :=
  (∀ s, l.validFrom = some s → dateTimeStamp s = true) ∧
  (∀ s, l.validUntil = some s → dateTimeStamp s = true)

/-- Bitstring Status List 3.5 / DID Resolution 8: the SHOULDs on an RFC 9457 object: a title and
a detail, "localized" by language negotiation (`Accept-Language`, delegated to HTTP:
`localized` is a parameter that tells whether a string is a localisation chosen for the
requested languages). -/
def ProblemShouldOk (localized : String → Bool) (p : ProblemDetails) : Prop :=
  (∃ t, p.title = some t ∧ localized t = true) ∧ (∃ d, p.detail = some d ∧ localized d = true)

/-- Bitstring Status List 3.5, complete: the MUST on `type` and the SHOULDs on `title`/`detail`. -/
def ProblemFullOk (isUrl : String → Bool) (localized : String → Bool) (p : ProblemDetails) :
    Prop :=
  ProblemTypeOk isUrl p ∧ ProblemShouldOk localized p

/-- DID Resolution 8, complete: `type` is a URL (MUST); `title`, `detail` and their
localisation (SHOULD). -/
def ErrorObjectFullOk (isUrl : String → Bool) (localized : String → Bool)
    (p : ProblemDetails) : Prop :=
  ErrorObjectOk isUrl p ∧ ProblemShouldOk localized p

/-- DID Resolution 3: "its associated value MUST be a scalar value string serialized into ASCII
according to section 3.1 of RFC3987": `rfc3987Serialized` (the RFC 3987 section 3.1 mapping
result) is a parameter; the value must be that serialization and ASCII. -/
def DidParamsRfc3987 (rfc3987Serialized : String → Bool) (xsdDateTime : String → Bool)
    (u : DidUrl) : Prop :=
  DidParamsWF xsdDateTime u ∧
  ∀ p ∈ DidParam.all, ∀ v ∈ u.params p.name, rfc3987Serialized v = true

/-- DID Resolution 4: `didDocument` "a DID document in a conformant representation"; its `id`
is string-equal to the DID.  `conformantRepresentation` (DID Core, per representation) is a
parameter. -/
def DidDocumentConformant (conformantRepresentation : Json → Prop) (did : String)
    (res : ResolutionResult) : Prop :=
  ∀ doc, res.didDocument = some doc →
    conformantRepresentation doc ∧ doc.getStr? "id" = some did

/-- DID Resolution 4.2 / 4.3 `proof`: "the value MUST be a set where each item is a map": an array
without duplicate items, each an object. -/
def ProofIsSet (p : Json) : Prop :=
  ∃ xs, p = .arr xs ∧ xs.Nodup ∧ ∀ x ∈ xs, x.isObj = true

/-- 4.2: the `proof` of the resolution metadata is a set of maps. -/
def ResolutionMetadataProofSet (m : Json) : Prop :=
  ∀ p, m.get? "proof" = some p → ProofIsSet p

/-- 4.3: the `proof` of the DID document metadata is a set of maps. -/
def DocumentMetadataProofSet (m : Json) : Prop :=
  ∀ p, m.get? "proof" = some p → ProofIsSet p

/-- DID Resolution 9.1: "All HTTPS bindings MUST use TLS" and the TLS certificate rules
(RFC 8446, delegated: `tlsSession` says that a TLS session with a valid certificate for the
host, which may be an IP address, protects the request). -/
def HttpsBindingUsesTls (tlsSession : HttpRequest → Prop) (req : HttpRequest) : Prop :=
  usesTls req = true ∧ tlsSession req

example : ProofIsSet (.arr [.obj [("a", .null)], .obj []]) :=
  ⟨_, rfl, by simp, by decide⟩

example : ¬ ProofIsSet (.arr [.obj [], .obj []]) := by
  rintro ⟨xs, h, hn, -⟩
  cases h
  simp at hn

/-! ## COSE_Sign1 with any unprotected header -/

open Jose

/-- Skip `pending` CBOR data items (RFC 8949), whatever their type (heads with argument 0-26 as
in `cborHead`; indefinite lengths and 8-byte arguments are not read).  `fuel` bounds the number
of heads read. -/
def cborSkipN : Nat → Nat → Bytes → Option Bytes
  | 0, pending, b => if pending = 0 then some b else none
  | fuel + 1, pending, b =>
      if pending = 0 then some b
      else do
        let (m, n, r) ← cborHead b
        if m = 2 ∨ m = 3 then
          (if r.length < n then none else cborSkipN fuel (pending - 1) (r.drop n))
        else if m = 4 then cborSkipN fuel (pending - 1 + n) r
        else if m = 5 then cborSkipN fuel (pending - 1 + 2 * n) r
        else if m = 6 then cborSkipN fuel pending r
        else cborSkipN fuel (pending - 1) r

/-- Skip one CBOR data item. -/
def cborSkip (fuel : Nat) (b : Bytes) : Option Bytes := cborSkipN fuel 1 b

/-- RFC 9052 COSE_Sign1 with its unprotected header map kept as raw CBOR bytes. -/
structure CoseSign1U where
  protectedBytes : Bytes
  unprotectedBytes : Bytes
  payload : Bytes
  signature : Bytes
  deriving DecidableEq, Repr

/-- Read a tagged COSE_Sign1 (tag 18, array of 4) whose unprotected header is any CBOR map:
3.3.1 "MUST use COSE_Sign1" without the restriction to an empty unprotected header. -/
def parseCoseSign1U (b : Bytes) : Option CoseSign1U := do
  let (m1, t, r1) ← cborHead b
  if m1 ≠ 6 ∨ t ≠ 18 then none
  let (m2, n, r2) ← cborHead r1
  if m2 ≠ 4 ∨ n ≠ 4 then none
  let (p, r3) ← cborBstr r2
  let (m4, _, _) ← cborHead r3
  if m4 ≠ 5 then none
  let r4 ← cborSkip 8 r3
  let (pl, r5) ← cborBstr r4
  let (sg, r6) ← cborBstr r5
  if !r6.isEmpty then none
  pure ⟨p, r3.take (r3.length - r4.length), pl, sg⟩

/-- The earlier reader is the special case of an empty unprotected header. -/
example : parseCoseSign1U [0xd2, 0x84, 0x41, 0x01, 0xa0, 0x41, 0x61, 0x41, 0x62] =
    some ⟨[1], [0xa0], [0x61], [0x62]⟩ := by decide

/-- A non-empty unprotected header (map {4: h'01'}) is read. -/
example : parseCoseSign1U [0xd2, 0x84, 0x41, 0x01, 0xa1, 0x04, 0x41, 0x01, 0x41, 0x61, 0x41, 0x62] =
    some ⟨[1], [0xa1, 0x04, 0x41, 0x01], [0x61], [0x62]⟩ := by decide

/-- The old reader's results are the new reader's results (empty unprotected map). -/
example : (parseCoseSign1 [0xd2, 0x84, 0x41, 0x01, 0xa0, 0x41, 0x61, 0x41, 0x62]).isSome = true := by
  decide

/-- 3.3.1: the verification of a COSE_Sign1 with any unprotected header is the parameter
`verify`; the payload is the unsecured credential. -/
def verifyCoseU (verify : CoseSign1U → Bool) (decodePayload : Bytes → Option Json)
    (inputDocument : Bytes) : Option Json := do
  let s ← parseCoseSign1U inputDocument
  if !verify s then none
  decodePayload s.payload

end Owl2Verify.SemWeb.Full.VcExtras
