import Owl2Verify.SemWeb.Full.Did11.Examples
/-!
# The did:key Method v0.9 (W3C CCG draft)

https://w3c-ccg.github.io/did-key-spec/ (Community Group draft, saved 12 Dec 2026; served
copy last modified 2 Nov 2025).  Written out:

* the identifier syntax (`did-key-format`, `mb-value`), base58-btc (Multibase prefix `z`),
  unsigned varint (Multicodec header);
* the algorithms "Document Creation", "Signature Method Creation", "Decode Public Key",
  "Encryption Method Creation", "Derive Encryption Key", "Context Creation", and Read
  (= Document Creation); Update and Deactivate are not supported.

Cryptography is a parameter (`KeyCrypto`): checking that bytes are a valid public key,
Ed25519 → X25519 conversion, and JWK encoding ("Encode JWK Algorithm", which delegates to the
JOSE RFCs).  base64url Multibase (prefix `u`) is accepted by the ABNF but rejected by Document
Creation ("MUST ... begin with the letter z"), so it is not decoded.
-/

namespace Owl2Verify.SemWeb.Full.Did11.DidKey

open Owl2Verify.SemWeb.Full.Did11

/-! ## Multibase base58-btc and Multicodec varints -/

/-- The base58-btc alphabet. -/
def b58Alphabet : List Char := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

def b58Index (c : Char) : Option Nat := b58Alphabet.idxOf? c

/-- Big-endian bytes of `n` (no leading zeros), with fuel. -/
def natToBytesAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n = 0 then acc else natToBytesAux fuel (n / 256) ((n % 256).toUInt8 :: acc)

def natToBytes (n : Nat) (fuel : Nat) : List UInt8 := natToBytesAux fuel n []

def bytesToNat (bs : List UInt8) : Nat := bs.foldl (fun n b => n * 256 + b.toNat) 0

/-- base58-btc decoding (leading `1` = zero byte). -/
def b58Decode (s : List Char) : Option (List UInt8) := do
  let zeros := (s.takeWhile (· == '1')).length
  let rest := s.dropWhile (· == '1')
  let n ← rest.foldlM (fun n c => (b58Index c).map (fun i => n * 58 + i)) 0
  pure (List.replicate zeros 0 ++ natToBytes n (rest.length + 1))

/-- base58 digits of `n`, with fuel. -/
def natToB58Aux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n = 0 then acc else natToB58Aux fuel (n / 58) (b58Alphabet.getD (n % 58) '?' :: acc)

/-- base58-btc encoding. -/
def b58Encode (bs : List UInt8) : List Char :=
  let zeros := (bs.takeWhile (· == 0)).length
  List.replicate zeros '1' ++ natToB58Aux (2 * bs.length + 1) (bytesToNat bs) []

/-- Unsigned varint decoding (multiformats: 7 bits per byte, least significant group first,
high bit = continuation). -/
def varintDecode : List UInt8 → Nat → Nat → Option (Nat × List UInt8)
  | [], _, _ => none
  | b :: r, shift, acc =>
    let v := acc + (b.toNat % 128) * 2 ^ shift
    if b.toNat < 128 then some (v, r) else varintDecode r (shift + 7) v

def varintEncodeAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: varintEncodeAux fuel (n / 128)

def varintEncode (n : Nat) : List UInt8 := varintEncodeAux 10 n

/-! ## Identifier syntax -/

/-- `mb-value := (z[a-km-zA-HJ-NP-Z1-9]+|u[A-Za-z0-9_-]+)`. -/
def isMbValue : List Char → Bool
  | 'z' :: r => !r.isEmpty && r.all (fun c => b58Alphabet.contains c)
  | 'u' :: r => !r.isEmpty && r.all (fun c => isALPHA c || isDIGIT c || c == '_' || c == '-')
  | _ => false

/-- `did-key-format := did:key:<mb-value>`. -/
def isDidKeyFormat (s : String) : Bool :=
  match s.toList with
  | 'd' :: 'i' :: 'd' :: ':' :: 'k' :: 'e' :: 'y' :: ':' :: mb => isMbValue mb
  | _ => false

/-- Every `did-key-format` identifier is a DID (the `mb-value` characters are `idchar`s). -/
theorem didKey_examples_are_dids :
    isDidKeyFormat "did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK" = true ∧
    isDid "did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK" = true ∧
    isDidKeyFormat "did:key:z0OIl" = false ∧ isDidKeyFormat "did:key:u-_aZ09" = true := by
  decide +kernel

/-! ## Algorithms -/

/-- The errors the algorithms raise. -/
inductive DidKeyError where
  | invalidDid | invalidPublicKeyLength | invalidPublicKey | invalidDidUrl
  | unsupportedPublicKeyType | invalidPublicKeyType
  deriving DecidableEq, Repr

/-- The options of Document Creation. -/
structure Options where
  publicKeyFormat : String
  enableExperimentalPublicKeyTypes : Bool
  defaultContext : List String
  enableEncryptionKeyDerivation : Bool

/-- The defaults the text recommends: "a reasonable default for the options.publicKeyFormat
value such as JsonWebKey or Multikey", experimental types "SHOULD be set to false",
defaultContext "SHOULD be set to an array where the first element is the string value
https://www.w3.org/ns/did/v1". -/
def recommendedOptions : Options where
  publicKeyFormat := "Multikey"
  enableExperimentalPublicKeyTypes := false
  defaultContext := ["https://www.w3.org/ns/did/v1"]
  enableEncryptionKeyDerivation := true

/-- Cryptography the method delegates (parameter). -/
structure KeyCrypto where
  /-- "Ensure the rawPublicKeyBytes are a proper encoding of the public key type". -/
  validPublicKey : Nat → List UInt8 → Bool
  /-- "derive a public X25519 encryption key by using the rawPublicKeyBytes and the algorithm
  defined in [[OSCORE]] for Curve25519 in Section 2.4.2". -/
  deriveX25519 : List UInt8 → List UInt8
  /-- "Encode JWK Algorithm" (JOSE RFCs; `d` not present). -/
  encodeJwk : Nat → List UInt8 → List (String × V)
  /-- The public key formats "known to the implementation". -/
  knownFormats : List String

/-- Signature Method Creation table: Multicodec value → public key byte length. -/
def signatureKeyLengths : List (Nat × Nat) :=
  [(0xe7, 33), (0xec, 32), (0xed, 32), (0x1200, 33), (0x1201, 49)]

/-- Encryption Method Creation table. -/
def encryptionKeyLengths : List (Nat × Nat) := [(0xec, 32)]

/-- Decode Public Key Algorithm: base58-btc decode, Multicodec header by varint decoding, the
remaining bytes.  A value that does not decode raises `invalidDid` (the text names no
error). -/
def decodePublicKey (multibaseValue : String) : Except DidKeyError (Nat × List UInt8) :=
  match multibaseValue.toList with
  | 'z' :: r =>
    match b58Decode r with
    | some bytes =>
      match varintDecode bytes 0 0 with
      | some (codec, raw) => .ok (codec, raw)
      | none => .error .invalidDid
    | none => .error .invalidDid
  | _ => .error .invalidDid

/-- Key length check against a table; a Multicodec value not in the table has no expected
length and raises `invalidPublicKeyLength` (choice; Observation). -/
def checkLength (table : List (Nat × Nat)) (codec : Nat) (raw : List UInt8) :
    Except DidKeyError Unit :=
  match table.find? (·.1 == codec) with
  | some (_, n) => if raw.length == n then .ok () else .error .invalidPublicKeyLength
  | none => .error .invalidPublicKeyLength

/-- The steps shared by both method creation algorithms after the id is set. -/
def finishMethod (K : KeyCrypto) (opts : Options) (allowed : List String) (identifier vmId : String)
    (mbForMultikey : String) (codec : Nat) (raw : List UInt8) : Except DidKeyError V := do
  if !isDidUrl vmId then throw .invalidDidUrl
  let fmt := opts.publicKeyFormat
  if !K.knownFormats.contains fmt then throw .unsupportedPublicKeyType
  if !opts.enableExperimentalPublicKeyTypes && !allowed.contains fmt then
    throw .invalidPublicKeyType
  if !isDid identifier then throw .invalidDid
  let base : List (String × V) := [("id", .string vmId), ("type", .string fmt),
    ("controller", .string identifier)]
  if fmt == "JsonWebKey" then pure (.map (base ++ [("publicKeyJwk", .map (K.encodeJwk codec raw))]))
  else if allowed.contains fmt && fmt != "JsonWebKey" then
    pure (.map (base ++ [("publicKeyMultibase", .string mbForMultikey)]))
  else pure (.map base)

/-- Signature Method Creation Algorithm.  The id is `identifier # multibaseValue`, as in every
example; the text says "concatenating identifier, a hash character (#), and the
multicodecValue" (Observation). -/
def signatureMethod (K : KeyCrypto) (identifier multibaseValue : String) (opts : Options) :
    Except DidKeyError V := do
  let (codec, raw) ← decodePublicKey multibaseValue
  checkLength signatureKeyLengths codec raw
  if !K.validPublicKey codec raw then throw .invalidPublicKey
  finishMethod K opts ["Multikey", "JsonWebKey", "Ed25519VerificationKey2020"] identifier
    (identifier ++ "#" ++ multibaseValue) multibaseValue codec raw

/-- Derive Encryption Key Algorithm.  For a Multicodec value other than `0xed` the text leaves
`generatedPublicEncryptionKeyBytes` unset; this raises `invalidPublicKeyType` (choice). -/
def deriveEncryptionKey (K : KeyCrypto) (multibaseValue : String) :
    Except DidKeyError (Nat × List UInt8) := do
  let (codec, raw) ← decodePublicKey multibaseValue
  if codec == 0xed then pure (0xec, K.deriveX25519 raw) else throw .invalidPublicKeyType

/-- "Create the multibaseValue by concatenating the letter 'z' and the base58-btc encoding of
the concatenation of the multicodecValue and the rawPublicKeyBytes" (the Multicodec value as
its varint, as Decode Public Key expects). -/
def encodeMultibase (codec : Nat) (raw : List UInt8) : String :=
  String.ofList ('z' :: b58Encode (varintEncode codec ++ raw))

/-- Encryption Method Creation Algorithm. -/
def encryptionMethod (K : KeyCrypto) (identifier multibaseValue : String) (opts : Options) :
    Except DidKeyError V := do
  let (codec, raw) ← deriveEncryptionKey K multibaseValue
  checkLength encryptionKeyLengths codec raw
  let mb := encodeMultibase codec raw
  finishMethod K opts ["Multikey", "JsonWebKey", "X25519KeyAgreementKey2020"] identifier
    (identifier ++ "#" ++ mb) mb codec raw

/-- Context Creation table: verification method `type` → context URL. -/
def contextTable : List (String × String) :=
  [("Ed25519VerificationKey2020", "https://www.w3.org/ns/did/v1.1"),
   ("X25519KeyAgreementKey2020", "https://www.w3.org/ns/did/v1.1"),
   ("JsonWebKey", "https://www.w3.org/ns/did/v1.1"),
   ("Multikey", "https://www.w3.org/ns/did/v1.1")]

def addContextFor (acc : List String) (v : V) : List String :=
  match (v.get? "type").bind Value.str? with
  | some t => match (contextTable.find? (·.1 == t)).map (·.2) with
    | some url => if acc.contains url then acc else acc ++ [url]
    | none => acc
  | none => acc

/-- Context Creation Algorithm, literally: "For every object in every verification
relationship listed in document, add a string value to the contextArray based on the object
type value, if it doesn't already exist". -/
def contextCreation (doc : V) (opts : Options) : List String :=
  relationshipNames.foldl (fun acc r =>
    (((doc.get? r).map Value.items).getD []).foldl
      (fun acc v => match v with | .map _ => addContextFor acc v | _ => acc) acc)
    opts.defaultContext

/-- The same over the `verificationMethod` objects (the reading the example output suggests). -/
def contextCreationVm (doc : V) (opts : Options) : List String :=
  (((doc.get? "verificationMethod").map Value.items).getD []).foldl addContextFor opts.defaultContext

/-- Split on `:` (fuel: one more than the length, each round consumes a colon). -/
def splitColonAux : Nat → List Char → List (List Char)
  | 0, l => [l]
  | n + 1, l =>
    match splitFirst (· == ':') l with
    | (a, []) => [a]
    | (a, _ :: r) => a :: splitColonAux n r

def splitColon (l : List Char) : List (List Char) := splitColonAux (l.length + 1) l

/-- "The version MUST be convertible to a positive integer value". -/
def positiveInt (l : List Char) : Bool :=
  !l.isEmpty && l.all isDIGIT && l.any (· != '0')

/-- Document Creation Algorithm (and Read). -/
def documentCreation (K : KeyCrypto) (identifier : String) (opts : Options) :
    Except DidKeyError V := do
  let parts := splitColon identifier.toList
  let (scheme, method, version, mb) ← (match parts with
    | [a, b, c] => pure (a, b, "1".toList, c)
    | [a, b, c, d] => pure (a, b, c, d)
    | _ => throw DidKeyError.invalidDid : Except DidKeyError _)
  if !(scheme == "did".toList && method == "key".toList && positiveInt version &&
       mb.head? == some 'z') then throw .invalidDid
  let mbValue := String.ofList mb
  let svm ← signatureMethod K identifier mbValue opts
  if !isDid identifier then throw .invalidDid
  let svmId := ((svm.get? "id").bind Value.str?).getD ""
  let rels : List (String × V) :=
    ["authentication", "assertionMethod", "capabilityInvocation", "capabilityDelegation"].map
      (fun r => (r, .set [.string svmId]))
  let (vms, ka) ← (if opts.enableEncryptionKeyDerivation then do
      let evm ← encryptionMethod K identifier mbValue opts
      let evmId := ((evm.get? "id").bind Value.str?).getD ""
      pure ([svm, evm], [("keyAgreement", Value.set [.string evmId])])
    else pure ([svm], []) : Except DidKeyError (List V × List (String × V)))
  let doc0 : V := .map ([("id", .string identifier), ("verificationMethod", .set vms)] ++ rels ++ ka)
  let ctx := contextCreation doc0 opts
  match doc0 with
  | .map kvs => pure (.map (kvs ++ [("@context", .list (ctx.map Value.string))]))
  | v => pure v

/-! ## Operations as a DID method (DID 1.1, Section 7) -/

/-- did:key as a `MethodSpec`: name `key`, one format (`mb-value`, base58-btc). -/
def didKeyMethod : MethodSpec where
  methodName := "key"
  msidFormats := [isMbValue]
  caseSensitive := true
  normalize := id
  pathRule _ := false
  queryRule _ := false
  fragmentRule := fun l => l.all idPlain
  registered := true

theorem didKey_name : MethodName "key".toList := methodNameB_iff.1 (by decide)

/-! ## Test vectors -/

/-- The fixture key data: the raw bytes of the spec's Ed25519 key and its X25519 key (both
from the spec's "Ed25519 with X25519" test vector). -/
def rawOf (mb : String) : List UInt8 :=
  match decodePublicKey mb with
  | .ok (_, raw) => raw
  | .error _ => []

/-- A fixture `KeyCrypto` for the test vector: every key is valid, and the X25519 conversion
of the test-vector Ed25519 key is the spec's X25519 key.  This is a lookup, not cryptography. -/
def fixtureCrypto : KeyCrypto where
  validPublicKey _ _ := true
  deriveX25519 raw :=
    if raw == rawOf "z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"
    then rawOf "z6LSj72tK8brWgZja8NLRwPigth2T9QRiG1uH9oKZuKjdh9p" else raw
  encodeJwk _ _ := [("kty", .string "OKP")]
  knownFormats := ["Multikey", "JsonWebKey", "Ed25519VerificationKey2020",
    "X25519KeyAgreementKey2020"]

def codecAndLength (mb : String) : Option (Nat × Nat) :=
  match decodePublicKey mb with
  | .ok (c, raw) => some (c, raw.length)
  | .error _ => none

/-- Test vectors: Multicodec value and key length of each test-vector key, as the tables give
them (ed25519-pub 0xed / 32, x25519-pub 0xec / 32, secp256k1-pub 0xe7 / 33, p256-pub 0x1200 /
33, p384-pub 0x1201 / 49). -/
theorem test_vector_codecs :
    codecAndLength "z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK" = some (0xed, 32) ∧
    codecAndLength "z6Mkf5rGMoatrSj1f4CyvuHBeXJELe9RPdzo2PKGNCKVtZxP" = some (0xed, 32) ∧
    codecAndLength "z6LSj72tK8brWgZja8NLRwPigth2T9QRiG1uH9oKZuKjdh9p" = some (0xec, 32) ∧
    codecAndLength "zQ3shokFTS3brHcDQrn82RUDfCZESWL1ZdCEJwekUDPQiYBme" = some (0xe7, 33) ∧
    codecAndLength "zQ3shtxV1FrJfhqE1dvxYRcCknWNjHc3c5X1y3ZSoPDi2aur2" = some (0xe7, 33) ∧
    codecAndLength "zQ3shZc2QzApp2oymGvQbzP8eKheVshBHbU4ZYjeXqwSKEn6N" = some (0xe7, 33) ∧
    codecAndLength "zDnaerx9CtbPJ1q36T5Ln5wYt3MQYeGRG5ehnPAmxcf5mDZpv" = some (0x1200, 33) ∧
    codecAndLength "z82LkvCwHNreneWpsgPEbV3gu1C6NFJEBg4srfJ5gdxEsMGRJUz2sG9FE42shbn2xkZJh54" =
      some (0x1201, 49) := by
  decide +kernel

/-- Re-encoding a decoded test vector gives the same string back. -/
theorem test_vector_reencode :
    (match decodePublicKey "z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK" with
     | .ok (c, raw) => encodeMultibase c raw
     | .error _ => "") = "z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK" ∧
    (match decodePublicKey "zDnaerx9CtbPJ1q36T5Ln5wYt3MQYeGRG5ehnPAmxcf5mDZpv" with
     | .ok (c, raw) => encodeMultibase c raw
     | .error _ => "") = "zDnaerx9CtbPJ1q36T5Ln5wYt3MQYeGRG5ehnPAmxcf5mDZpv" := by
  decide +kernel

/-- The BLS12-381 test vector decodes to Multicodec `0xeb` (bls12_381-g2-pub) with 96 bytes,
which the Signature Method Creation table does not list, so the algorithm cannot create its
verification method (Observation). -/
theorem bls_vector_not_in_table :
    codecAndLength "zUC7EK3ZakmukHhuncwkbySmomv3FmrkmS36E4Ks5rsb6VQSRpoCrx6Hb8e2Nk6UvJFSdyw9NK1scFXJp21gNNYFjVWNgaqyGnkyhtagagCpQb5B7tagJu3HDbjQ8h5ypoHjwBb" = some (0xeb, 96) ∧
    (match signatureMethod fixtureCrypto
      "did:key:zUC7EK3ZakmukHhuncwkbySmomv3FmrkmS36E4Ks5rsb6VQSRpoCrx6Hb8e2Nk6UvJFSdyw9NK1scFXJp21gNNYFjVWNgaqyGnkyhtagagCpQb5B7tagJu3HDbjQ8h5ypoHjwBb"
      "zUC7EK3ZakmukHhuncwkbySmomv3FmrkmS36E4Ks5rsb6VQSRpoCrx6Hb8e2Nk6UvJFSdyw9NK1scFXJp21gNNYFjVWNgaqyGnkyhtagagCpQb5B7tagJu3HDbjQ8h5ypoHjwBb"
      recommendedOptions with
     | .error e => e == .invalidPublicKeyLength
     | .ok _ => false) = true := by
  decide +kernel

def tvDid : String := "did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"
def tvSigId : String :=
  "did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK#z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"
def tvEncId : String :=
  "did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK#z6LSj72tK8brWgZja8NLRwPigth2T9QRiG1uH9oKZuKjdh9p"

/-- The created document for the spec's Ed25519 key (recommended options). -/
def tvDoc : Except DidKeyError V := documentCreation fixtureCrypto tvDid recommendedOptions

/-- The spec's example: the signature verification method, the four relationships referencing
it, the derived X25519 key `z6LSj72...`, and its id.  The created `@context` is
`["https://www.w3.org/ns/did/v1"]`, not the example's `["https://www.w3.org/ns/did/v1.1"]`
(Observation). -/
theorem tv_document :
    (match tvDoc with
     | .ok d =>
       (d.get? "id") == (some (.string tvDid)) &&
       ((d.get? "verificationMethod").map Value.items) == (some [
         .map [("id", .string tvSigId), ("type", .string "Multikey"),
               ("controller", .string tvDid),
               ("publicKeyMultibase", .string "z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK")],
         .map [("id", .string tvEncId), ("type", .string "Multikey"),
               ("controller", .string tvDid),
               ("publicKeyMultibase", .string "z6LSj72tK8brWgZja8NLRwPigth2T9QRiG1uH9oKZuKjdh9p")]]) &&
       (d.get? "authentication") == (some (.set [.string tvSigId])) &&
       (d.get? "capabilityDelegation") == (some (.set [.string tvSigId])) &&
       (d.get? "keyAgreement") == (some (.set [.string tvEncId])) &&
       (d.get? "@context") == (some (.list [.string "https://www.w3.org/ns/did/v1"]))
     | .error _ => false) = true := by
  decide +kernel

/-- The created document conforms to DID 1.1 Sections 4 and 5 (with the default parameters). -/
theorem tv_document_conforms :
    (match tvDoc with
     | .ok (.map kvs) => checkDocument defaultParams
         (.map (kvs.filter (fun p => p.1 != "@context")) : V)
     | _ => false) = true := by
  decide +kernel

/-- Context Creation: neither the literal reading (objects in relationships) nor the
`verificationMethod` reading gives the example's `["https://www.w3.org/ns/did/v1.1"]` with the
recommended default context. -/
theorem context_creation_readings :
    (match tvDoc with
     | .ok d => contextCreationVm d recommendedOptions ==
         ["https://www.w3.org/ns/did/v1", "https://www.w3.org/ns/did/v1.1"]
     | .error _ => false) = true := by
  decide +kernel

/-- Document Creation rejects what the ABNF accepts: a base64url (`u`) `mb-value`. -/
theorem base64url_rejected :
    isDidKeyFormat "did:key:uAQID" = true ∧
    (match documentCreation fixtureCrypto "did:key:uAQID" recommendedOptions with
     | .error e => e == .invalidDid | .ok _ => false) = true := by
  decide +kernel

/-- The version component: `did:key:1:z...` passes the checks of Document Creation but is not a
`did-key-format`; version `0` is rejected. -/
theorem version_component :
    isDidKeyFormat "did:key:1:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK" = false ∧
    (match documentCreation fixtureCrypto
        "did:key:0:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK" recommendedOptions with
     | .error e => e == .invalidDid | .ok _ => false) = true := by
  decide +kernel

/-- Experimental types: a format outside the allowed list is rejected unless experimental
types are enabled. -/
theorem experimental_types :
    (match signatureMethod { fixtureCrypto with knownFormats := ["Foo"] } tvDid
        "z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"
        { recommendedOptions with publicKeyFormat := "Foo" } with
     | .error e => e == .invalidPublicKeyType | .ok _ => false) = true ∧
    (match signatureMethod fixtureCrypto tvDid "z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"
        { recommendedOptions with publicKeyFormat := "Foo" } with
     | .error e => e == .unsupportedPublicKeyType | .ok _ => false) = true := by
  decide +kernel

/-! ## did:key meets the formal parts of DID 1.1, 7.1 -/

theorem b58_idPlain : ∀ c ∈ b58Alphabet, idPlain c = true := by decide

theorem allIdPlain_starTok : ∀ l : List Char, l.all idPlain = true → starTok msidPlain l = true
  | [], _ => rfl
  | c :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hne : c ≠ '%' := by intro e; subst e; exact absurd h.1 (by decide)
    rw [starTok_cons_ne hne]
    simp [msidPlain, h.1, allIdPlain_starTok r h.2]

theorem allIdPlain_msid {l : List Char} (hne : l ≠ []) (h : l.all idPlain = true) : Msid l := by
  apply msidB_iff.1
  simp only [msidB, allIdPlain_starTok l h, Bool.true_and, lastNotColon]
  cases e : l.getLast? with
  | none => simp at e; exact absurd e hne
  | some c =>
    have hc : idPlain c = true := by
      have hm : c ∈ l := List.mem_of_getLast? e
      exact List.all_eq_true.1 h c hm
    have : c ≠ ':' := by intro e'; subst e'; revert hc; decide
    simpa using this

theorem mbValue_all_idPlain {l : List Char} (h : isMbValue l = true) :
    l ≠ [] ∧ l.all idPlain = true := by
  unfold isMbValue at h
  split at h
  next r =>
    simp only [Bool.and_eq_true] at h
    refine ⟨by simp, ?_⟩
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨by decide, List.all_eq_true.2 (fun c hc => b58_idPlain c ?_)⟩
    have := List.all_eq_true.1 h.2 c hc
    simpa using this
  next r =>
    simp only [Bool.and_eq_true] at h
    refine ⟨by simp, ?_⟩
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨by decide, List.all_eq_true.2 (fun c hc => ?_)⟩
    have := List.all_eq_true.1 h.2 c hc
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    simp only [idPlain, Bool.or_eq_true, beq_iff_eq]
    rcases this with ((h1 | h1) | h1) | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
    · exact Or.inr h1
    · exact Or.inl (Or.inr h1)
  next => simp at h

/-- Every `mb-value` is a `method-specific-id`, so every `did-key-format` identifier is a
conforming DID. -/
theorem mbValue_msid {l : List Char} (h : isMbValue l = true) : Msid l :=
  allIdPlain_msid (mbValue_all_idPlain h).1 (mbValue_all_idPlain h).2

theorem idPlain_fragment : ∀ l : List Char, l.all idPlain = true → Fragment l
  | [], _ => .nil
  | c :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hq : QF [c] := Or.inl (.ch (by simp [pcharPlain, isUnreserved]; simp [idPlain] at h
                                          ; rcases h.1 with ((((h1 | h1) | h1) | h1) | h1) <;> simp [h1]))
    exact (Star.cons hq (idPlain_fragment r h.2) : Star QF ([c] ++ r))

/-- did:key satisfies the formal requirements of DID 1.1 Section 7.1. -/
theorem didKey_syntax_reqs : MethodSyntaxReqs didKeyMethod where
  name := didKey_name
  formats := by
    intro f hf l hl
    simp [didKeyMethod] at hf
    subst hf
    exact mbValue_msid hl
  path := by intro l h; simp [didKeyMethod] at h
  query := by intro l h; simp [didKeyMethod] at h
  fragment := fun l h => idPlain_fragment l h

/-- Hence every did:key identifier is a conforming DID (7.1, 1.4). -/
theorem didKey_is_did (mb : List Char) (h : isMbValue mb = true) :
    Did (didKeyMethod.did mb) :=
  method_did_conforms didKeyMethod didKey_syntax_reqs isMbValue (by simp [didKeyMethod]) mb h

end Owl2Verify.SemWeb.Full.Did11.DidKey
