import Owl2Verify.SemWeb.Full.VcDataIntegrity.Ecdsa
import Owl2Verify.SemWeb.Full.VcDataIntegrity.Cbor

/-!
# ECDSA Cryptosuites v1.0: selective disclosure (`ecdsa-sd-2023`)

Sections 3.4 (selective disclosure functions), 3.5 (`ecdsa-sd-2023` functions) and 3.6
(`ecdsa-sd-2023` algorithms).  JSON-LD expansion, compaction and conversion to RDF, the RDF
Dataset Canonicalization (as the map from input blank node labels to canonical labels), HMAC,
the locally generated HMAC key and proof-scoped key pair, and the random string of
skolemization are parameters.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

/-- Parameters of `ecdsa-sd-2023`. -/
structure EcdsaSdEnv where
  base : EcdsaEnv
  /-- JSON-LD Expansion Algorithm (the result is an array). -/
  expand : Json → Json
  /-- JSON-LD Compaction Algorithm with a context. -/
  compact : Json → Json → Json
  /-- "Deserialize JSON-LD to RDF", serialized as an array of N-Quad strings (each ending in a
  newline); blank node labels written without the `_:` in the label map. -/
  toNQuads : Json → List String
  /-- RDF Dataset Canonicalization of the joined N-Quads: the canonical blank node identifier
  map (input label to canonical label, labels without `_:`); `none` when it aborts. -/
  canonicalIdMap : String → Option (List (String × String))
  /-- HMAC with "the same hash algorithm used in the signature algorithm": `hmac key data`. -/
  hmac : Bytes → Bytes → Bytes
  /-- 3.6.2 step 1: "a locally generated and exportable HMAC key ... the HMAC key MUST be the
  same length as the digest size; for SHA-256, this is 256 bits or 32 bytes." -/
  hmacKey : Bytes
  hmacKey_len : hmacKey.length = 32
  /-- 3.4.7: "a UUID string or other comparably random string". -/
  randomString : String
  /-- 3.6.5 step 2: "a locally generated P-256 ECDSA key pair": the compressed public key
  (33 bytes) and the private key. -/
  scopedPublicKey : Bytes
  scopedPrivateKey : Bytes

/-! ## Helpers on strings -/

/-- Code-point order on strings (the order of canonical N-Quads). -/
def charListLe : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a.toNat < b.toNat then true else if a.toNat == b.toNat then charListLe as bs else false

def strLe (a b : String) : Bool := charListLe a.toList b.toList

/-- Insertion sort (structural, so that the kernel can evaluate it). -/
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

def sortStrings (l : List String) : List String := sortBy strLe l

/-- The same on character lists. -/
def sortCharLists (l : List (List Char)) : List (List Char) := sortBy charListLe l

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Replace every blank node label `_:X` (X up to the next white space) by `f X` (fuel: the
length of the input). -/
def mapBlankLabelsF (f : String → String) : Nat → List Char → List Char
  | 0, l => l
  | n + 1, '_' :: ':' :: rest =>
    let lbl := rest.takeWhile (fun c => !isWs c)
    (f (String.ofList lbl)).toList ++ mapBlankLabelsF f n (rest.dropWhile (fun c => !isWs c))
  | n + 1, c :: rest => c :: mapBlankLabelsF f n rest
  | _ + 1, [] => []

def mapBlankLabels (f : String → String) (l : List Char) : List Char := mapBlankLabelsF f (l.length + 1) l

/-! ## 3.4 Selective disclosure functions -/

/-- A label map factory function: from a canonical identifier map to a blank node identifier
map. -/
abbrev LabelMapFactory := List (String × String) → List (String × String)

/-- 3.4.14 relabelBlankNodes: "each blank node identifier therein has been replaced with the
value associated with it as a key in labelMap" (labels without a map entry are kept). -/
def relabelChars (labelMap : List (String × String)) (s1 : List Char) : List Char :=
  mapBlankLabels (fun x => "_:" ++ (labelMap.lookup x).getD x) s1

def relabelBlankNodes (nquads : List String) (labelMap : List (String × String)) : List String :=
  nquads.map (fun s1 => String.ofList (relabelChars labelMap s1.toList))

/-- 3.4.1 labelReplacementCanonicalizeNQuads.  Step 3 ("Use the canonicalized dataset and
labelMap to produce the canonical N-Quads representation") is read as: relabel the input
N-Quads with `labelMap`, drop duplicates and sort in code point order. -/
def labelReplacementCanonicalizeNQuads (env : EcdsaSdEnv) (nquads : List String)
    (labelMapFactoryFunction : LabelMapFactory) :
    Except DiError (List (String × String) × List String) := do
  -- 1.
  let some canonicalIdMap := env.canonicalIdMap (String.join nquads) | .error .PROOF_GENERATION_ERROR
  -- 2.
  let labelMap := labelMapFactoryFunction canonicalIdMap
  -- 3.
  let canonicalNQuads := sortStrings (relabelBlankNodes nquads labelMap).eraseDups
  -- 4.
  pure (labelMap, canonicalNQuads)

/-- 3.4.2 labelReplacementCanonicalizeJsonLd. -/
def labelReplacementCanonicalizeJsonLd (env : EcdsaSdEnv) (document : Json)
    (labelMapFactoryFunction : LabelMapFactory) :
    Except DiError (List (String × String) × List String) :=
  labelReplacementCanonicalizeNQuads env (env.toNQuads document) labelMapFactoryFunction

/-- 3.4.3 createLabelMapFunction: "Use the canonical identifier from the value in entry as a key
in labelMap to get the new label".  Entries without a new label are dropped. -/
def createLabelMapFunction (labelMap : List (String × String)) : LabelMapFactory :=
  fun canonicalIdMap => canonicalIdMap.filterMap (fun e => (labelMap.lookup e.2).map (e.1, ·))

/-- 3.4.4 createHmacIdLabelMapFunction: "initialize it to "u" followed by appending a
base64url-no-pad encoded version of the digest value" (RFC 4648 base64url; Observation 8). -/
def createHmacIdLabelMapFunction (hmac : Bytes → Bytes) : LabelMapFactory :=
  fun canonicalIdMap => canonicalIdMap.map (fun e => (e.1, "u" ++ base64urlNoPadEncode (hmac (Cbor.utf8 e.2))))

/-- 3.4.5 skolemizeNQuads: blank node `_:X` becomes `<urn:` urnScheme `:X>`. -/
def skolemizeNQuads (inputNQuads : List String) (urnScheme : String) : List String :=
  inputNQuads.map (fun s1 => String.ofList (mapBlankLabels
    (fun x => "<urn:" ++ urnScheme ++ ":" ++ x ++ ">") s1.toList))

/-- Replace `<urn:` scheme `:X>` by `_:X` (fuel: the length of the input). -/
def deskolemizeChars (pre : List Char) : Nat → List Char → List Char
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, c :: rest =>
    match dropPrefix? pre (c :: rest) with
    | some after =>
      if after.contains '>' then
        '_' :: ':' :: (after.takeWhile (· != '>') ++ deskolemizeChars pre n ((after.dropWhile (· != '>')).drop 1))
      else c :: deskolemizeChars pre n rest
    | none => c :: deskolemizeChars pre n rest

/-- 3.4.6 deskolemizeNQuads: "replacing any occurrence of a URN ("urn:"), plus the input custom
scheme (urnScheme), plus a colon (":"), and the value of the blank node identifier with a blank
node prefix ("_:"), plus the value". -/
def deskolemizeNQuads (inputNQuads : List String) (urnScheme : String) : List String :=
  inputNQuads.map (fun s1 => String.ofList (deskolemizeChars ("<urn:" ++ urnScheme ++ ":").toList (s1.length + 1) s1.toList))

/-- 3.4.7 skolemizeExpandedJsonLd (fuel bounds the depth and length; `count` is threaded). -/
def skolemizeExpanded : Nat → String → String → Nat → List Json → List Json × Nat
  | 0, _, _, count, _ => ([], count)
  | _ + 1, _, _, count, [] => ([], count)
  | f + 1, urnScheme, randomString, count, element :: rest =>
    let (e', count) : Json × Nat := match element with
      | .obj kvs =>
        -- 2.1
        if kvs.any (·.1 == "@value") then (element, count)
        else
          -- 2.2
          let (props, count) := kvs.foldl (fun (acc : List (String × Json) × Nat) kv =>
            match kv.2 with
            | .arr xs =>
              let r := skolemizeExpanded f urnScheme randomString acc.2 xs
              (acc.1 ++ [(kv.1, .arr r.1)], r.2)
            | v =>
              let r := skolemizeExpanded f urnScheme randomString acc.2 [v]
              (acc.1 ++ [(kv.1, r.1.headD .null)], r.2)) ([], count)
          let skolemizedNode := Json.obj props
          match skolemizedNode.get? "@id" with
          -- 2.3
          | none => (skolemizedNode.set "@id" (.str ("urn:" ++ urnScheme ++ "_" ++ randomString ++ "_" ++ natStr count)), count + 1)
          -- 2.4
          | some (.str i) =>
            if startsWith i "_:" then
              (skolemizedNode.set "@id" (.str ("urn:" ++ urnScheme ++ String.ofList (i.toList.drop 2))), count)
            else (skolemizedNode, count)
          | some _ => (skolemizedNode, count)
      | _ => (element, count)
    let r := skolemizeExpanded f urnScheme randomString count rest
    (e' :: r.1, r.2)

def skolemizeExpandedJsonLd (expanded : Json) (urnScheme randomString : String) (count : Nat) :
    Json × Nat :=
  let r := skolemizeExpanded 100000 urnScheme randomString count expanded.items
  (.arr r.1, r.2)

/-- 3.4.8 skolemizeCompactJsonLd: `(skolemizedExpandedDocument, skolemizedCompactDocument)`.
The URN scheme is `custom-scheme` (the text's default "custom-scheme:" with its colon would
give `urn:custom-scheme::` URNs in 3.4.5/3.4.6; Observation 23). -/
def skolemizeCompactJsonLd (env : EcdsaSdEnv) (document : Json) (urnScheme : String := "custom-scheme") :
    Json × Json :=
  let expanded := env.expand document
  let skolemizedExpandedDocument := (skolemizeExpandedJsonLd expanded (urnScheme ++ ":") env.randomString 0).1
  let skolemizedCompactDocument :=
    env.compact ((document.get? "@context").getD .null) skolemizedExpandedDocument
  (skolemizedExpandedDocument, skolemizedCompactDocument)

/-- 3.4.9 toDeskolemizedNQuads. -/
def toDeskolemizedNQuads (env : EcdsaSdEnv) (skolemizedDocument : Json) : List String :=
  deskolemizeNQuads (env.toNQuads skolemizedDocument) "custom-scheme"

/-- A path element of a JSON pointer. -/
inductive PathElem where
  | key (s : String)
  | idx (n : Nat)
  deriving DecidableEq, Repr

/-- JSON pointer unescaping: `~1` is `/`, `~0` is `~`. -/
def unescapePointer : List Char → List Char
  | '~' :: '1' :: r => '/' :: unescapePointer r
  | '~' :: '0' :: r => '~' :: unescapePointer r
  | c :: r => c :: unescapePointer r
  | [] => []

/-- 3.4.10 jsonPointerToPaths. -/
def jsonPointerToPaths (pointer : String) : List PathElem :=
  let splitPath := (splitOnChar '/' pointer.toList).drop 1
  splitPath.map (fun path =>
    if !path.contains '~' then
      if !path.isEmpty && path.all isDig then .idx (natOfDigits path) else .key (String.ofList path)
    else .key (String.ofList (unescapePointer path)))

/-- 3.4.11 createInitialSelection. -/
def createInitialSelection (source : Json) : Json :=
  let selection := Json.obj []
  let selection := match source.get? "id" with
    | some (.str i) => if startsWith i "_:" then selection else selection.set "id" (.str i)
    | some v => selection.set "id" v
    | none => selection
  match source.get? "type" with
  | some t => selection.set "type" t
  | none => selection

/-- Stands for an undefined element of a sparse JavaScript array. -/
def undefinedElem : Json := .obj [("@undefined", .bool true)]

def isUndefinedElem (j : Json) : Bool := Json.eqF 4 j undefinedElem

def getAt (v : Json) : PathElem → Option Json
  | .key k => match v with
    | .obj _ => v.get? k
    | _ => none
  | .idx n => match v with
    | .arr xs => match xs[n]? with
      | some x => if isUndefinedElem x then none else some x
      | none => none
    | .obj _ => v.get? (natStr n)
    | _ => none

def setAt (v : Json) (p : PathElem) (x : Json) : Json :=
  match v, p with
  | .obj _, .key k => v.set k x
  | .obj _, .idx n => v.set (natStr n) x
  | .arr xs, .idx n =>
    if n < xs.length then .arr (xs.set n x)
    else .arr (xs ++ List.replicate (n - xs.length) undefinedElem ++ [x])
  | _, _ => v

/-- `{...a, ...b}`. -/
def objMerge (a b : Json) : Json :=
  match a, b with
  | .obj _, .obj kb => kb.foldl (fun acc kv => acc.set kv.1 kv.2) a
  | _, _ => b

/-- 3.4.12 selectPaths (functional: returns the updated selection). -/
def selectPaths : List PathElem → Json → Json → Except DiError Json
  | [], _, selected => pure selected
  | p :: ps, parentValue, selectedParent => do
    -- 5.3
    let some value := getAt parentValue p | .error .PROOF_GENERATION_ERROR
    -- 5.4-5.5
    let selectedValue := (getAt selectedParent p).getD
      (match value with | .arr _ => .arr [] | _ => createInitialSelection value)
    let newValue ← match ps with
      | [] =>
        -- 7.-9.
        pure (match value with
          | .arr _ => value
          | .obj _ => objMerge selectedValue value
          | _ => value)
      | _ => selectPaths ps value selectedValue
    -- 11.
    pure (setAt selectedParent p newValue)

/-- 3.4.13 step 6: "Make array dense by removing any undefined elements". -/
def densify : Nat → Json → Json
  | 0, j => j
  | f + 1, .arr xs => .arr ((xs.filter (fun x => !isUndefinedElem x)).map (densify f))
  | f + 1, .obj kvs => .obj (kvs.map (fun kv => (kv.1, densify f kv.2)))
  | _ + 1, j => j

/-- 3.4.13 selectJsonLd (`none` for "return null"). -/
def selectJsonLd (pointers : List String) (document : Json) : Except DiError (Option Json) := do
  if pointers.isEmpty then return none
  let selectionDocument := (createInitialSelection document).set "@context"
    ((document.get? "@context").getD .null)
  let selectionDocument ← pointers.foldlM
    (fun sel pointer => selectPaths (jsonPointerToPaths pointer) document sel) selectionDocument
  pure (some (densify 1000 selectionDocument))

/-- The result of 3.4.15 selectCanonicalNQuads. -/
structure SelectionResult where
  selectionDocument : Option Json
  deskolemizedNQuads : List String
  nquads : List String

/-- 3.4.15 selectCanonicalNQuads. -/
def selectCanonicalNQuads (env : EcdsaSdEnv) (pointers : List String) (skolemizedCompactDocument : Json)
    (labelMap : List (String × String)) : Except DiError SelectionResult := do
  let selectionDocument ← selectJsonLd pointers skolemizedCompactDocument
  let deskolemizedNQuads := match selectionDocument with
    | some d => toDeskolemizedNQuads env d
    | none => []
  pure { selectionDocument, deskolemizedNQuads,
         nquads := relabelBlankNodes deskolemizedNQuads labelMap }

/-- A group of 3.4.16. -/
structure Group where
  matching : List (Nat × String)
  nonMatching : List (Nat × String)
  deskolemizedNQuads : List String

/-- The result of 3.4.16 canonicalizeAndGroup. -/
structure GroupResult where
  groups : List (String × Group)
  skolemizedExpandedDocument : Json
  skolemizedCompactDocument : Json
  deskolemizedNQuads : List String
  labelMap : List (String × String)
  nquads : List String

/-- 3.4.16 step 7: split the canonical N-Quads by membership in a selection. -/
def groupOf (nquads : List String) (selectionResult : SelectionResult) : Group :=
  let indexed := nquads.zipIdx.map (fun p => (p.2, p.1))
  { matching := indexed.filter (fun e => selectionResult.nquads.contains e.2),
    nonMatching := indexed.filter (fun e => !selectionResult.nquads.contains e.2),
    deskolemizedNQuads := selectionResult.deskolemizedNQuads }

/-- 3.4.16 canonicalizeAndGroup. -/
def canonicalizeAndGroup (env : EcdsaSdEnv) (document : Json) (labelMapFactoryFunction : LabelMapFactory)
    (groupDefinitions : List (String × List String)) : Except DiError GroupResult := do
  -- 1.
  let (skolemizedExpandedDocument, skolemizedCompactDocument) := skolemizeCompactJsonLd env document
  -- 2.
  let deskolemizedNQuads := toDeskolemizedNQuads env skolemizedExpandedDocument
  -- 3.
  let (labelMap, nquads) ← labelReplacementCanonicalizeNQuads env deskolemizedNQuads labelMapFactoryFunction
  -- 4.-5.
  let selections ← groupDefinitions.mapM (fun g => do
    let r ← selectCanonicalNQuads env g.2 skolemizedCompactDocument labelMap
    pure (g.1, r))
  -- 6.-7.
  let groups := selections.map (fun s => (s.1, groupOf nquads s.2))
  pure { groups, skolemizedExpandedDocument, skolemizedCompactDocument, deskolemizedNQuads, labelMap, nquads }

/-- 3.4.17 hashMandatoryNQuads. -/
def hashMandatoryNQuads (mandatory : List String) (hasher : Bytes → Bytes) : Bytes :=
  hasher (Cbor.utf8 (String.join mandatory))

/-! ## 3.5 ecdsa-sd-2023 functions -/

/-- 3.5.1 serializeSignData. -/
def serializeSignData (proofHash publicKey mandatoryHash : Bytes) : Bytes :=
  proofHash ++ publicKey ++ mandatoryHash

def baseProofHeader : Bytes := [0xd9, 0x5d, 0x00]
def disclosureProofHeader : Bytes := [0xd9, 0x5d, 0x01]

/-- 3.5.2 serializeBaseProofValue.  Step 4 says base64url-no-pad "as described in the Multibase
section of Controlled Identifiers", whose 3.1 radix encoding differs from the RFC 4648 encoding
of the test vectors when the length is not a multiple of 3 (Observation 8); RFC 4648 is used. -/
def serializeBaseProofValueChars (baseSignature publicKey hmacKey : Bytes) (signatures : List Bytes)
    (mandatoryPointers : List String) : List Char :=
  let components := Cbor.arr [.bytes baseSignature, .bytes publicKey, .bytes hmacKey,
    .arr (signatures.map .bytes), .arr (mandatoryPointers.map (fun p => .text (Cbor.utf8 p)))]
  'u' :: b64Groups (baseProofHeader ++ Cbor.encode components)

def serializeBaseProofValue (baseSignature publicKey hmacKey : Bytes) (signatures : List Bytes)
    (mandatoryPointers : List String) : String :=
  String.ofList (serializeBaseProofValueChars baseSignature publicKey hmacKey signatures mandatoryPointers)

/-- 3.5.2 serializeBaseProofValue with step 4 as written: "the Multibase base64url-no-pad-encoding
of proofValue as described in the Multibase section of Controlled Identifiers", that is the CID
3.1 Base Encode with the `u` header (`multibaseEncode .u`).  `serializeBaseProofValue` is the
same algorithm with the RFC 4648 encoding of the test vectors (Observation 8). -/
def serializeBaseProofValueCid (baseSignature publicKey hmacKey : Bytes) (signatures : List Bytes)
    (mandatoryPointers : List String) : String :=
  let components := Cbor.arr [.bytes baseSignature, .bytes publicKey, .bytes hmacKey,
    .arr (signatures.map .bytes), .arr (mandatoryPointers.map (fun p => .text (Cbor.utf8 p)))]
  multibaseEncode .u (baseProofHeader ++ Cbor.encode components)

/-- The parsed base proof of 3.5.3. -/
structure BaseProof where
  baseSignature : Bytes
  publicKey : Bytes
  hmacKey : Bytes
  signatures : List Bytes
  mandatoryPointers : List String
  deriving Repr

/-- Steps 1-2 of 3.5.3 / 3.5.8: strip `u` and base64url-no-pad-decode. -/
def decodeUChars (proofValue : List Char) : Except DiError Bytes :=
  match proofValue with
  | 'u' :: rest => match base64urlNoPadDecode rest with
    | some b => .ok b
    | none => .error .PROOF_VERIFICATION_ERROR
  | _ => .error .PROOF_VERIFICATION_ERROR

def decodeU (proofValue : String) : Except DiError Bytes := decodeUChars proofValue.toList

/-- 3.5.3 parseBaseProofValue (on the characters of the proof value). -/
def parseBaseProofValueChars (proofValue : List Char) : Except DiError BaseProof := do
  let decodedProofValue ← decodeUChars proofValue
  if decodedProofValue.take 3 != baseProofHeader then .error .PROOF_VERIFICATION_ERROR
  let some (.arr [a, b, c, d, e]) := Cbor.decode (decodedProofValue.drop 3) | .error .PROOF_VERIFICATION_ERROR
  let some baseSignature := a.asBytes? | .error .PROOF_VERIFICATION_ERROR
  let some publicKey := b.asBytes? | .error .PROOF_VERIFICATION_ERROR
  let some hmacKey := c.asBytes? | .error .PROOF_VERIFICATION_ERROR
  let some signatures := d.asArr?.bind (·.mapM Cbor.asBytes?) | .error .PROOF_VERIFICATION_ERROR
  let some mandatoryPointers := e.asArr?.bind (·.mapM Cbor.asText?) | .error .PROOF_VERIFICATION_ERROR
  pure { baseSignature, publicKey, hmacKey, signatures, mandatoryPointers }

def parseBaseProofValue (proofValue : String) : Except DiError BaseProof :=
  parseBaseProofValueChars proofValue.toList

/-- 3.5.5 compressLabelMap. -/
def compressLabelMap (labelMap : List (String × String)) : Option (List (Nat × Bytes)) :=
  labelMap.mapM (fun e => do
    let k ← dropPrefix? "c14n".toList e.1.toList
    if k.isEmpty || !k.all isDig then none
    let v ← match e.2.toList with
      | 'u' :: r => base64urlNoPadDecode r
      | _ => none
    pure (natOfDigits k, v))

/-- 3.5.6 decompressLabelMap. -/
def decompressLabelMap (compressedLabelMap : List (Nat × Bytes)) : List (String × String) :=
  compressedLabelMap.map (fun e => ("c14n" ++ natStr e.1, "u" ++ base64urlNoPadEncode e.2))

/-- 3.5.7 serializeDerivedProofValue. -/
def serializeDerivedProofValueChars (baseSignature publicKey : Bytes) (signatures : List Bytes)
    (labelMap : List (String × String)) (mandatoryIndexes : List Nat) : Except DiError (List Char) := do
  let some compressedLabelMap := compressLabelMap labelMap | .error .PROOF_GENERATION_ERROR
  let components := Cbor.arr [.bytes baseSignature, .bytes publicKey, .arr (signatures.map .bytes),
    .map (compressedLabelMap.map (fun e => (.uint e.1, .bytes e.2))), .arr (mandatoryIndexes.map .uint)]
  pure ('u' :: b64Groups (disclosureProofHeader ++ Cbor.encode components))

def serializeDerivedProofValue (baseSignature publicKey : Bytes) (signatures : List Bytes)
    (labelMap : List (String × String)) (mandatoryIndexes : List Nat) : Except DiError String :=
  String.ofList <$> serializeDerivedProofValueChars baseSignature publicKey signatures labelMap mandatoryIndexes

/-- 3.5.7 serializeDerivedProofValue with the encoding as written (CID 3.1, as
`serializeBaseProofValueCid`). -/
def serializeDerivedProofValueCid (baseSignature publicKey : Bytes) (signatures : List Bytes)
    (labelMap : List (String × String)) (mandatoryIndexes : List Nat) : Except DiError String := do
  let some compressedLabelMap := compressLabelMap labelMap | .error .PROOF_GENERATION_ERROR
  let components := Cbor.arr [.bytes baseSignature, .bytes publicKey, .arr (signatures.map .bytes),
    .map (compressedLabelMap.map (fun e => (.uint e.1, .bytes e.2))), .arr (mandatoryIndexes.map .uint)]
  pure (multibaseEncode .u (disclosureProofHeader ++ Cbor.encode components))

/-- A CBOR map of integers to byte strings. -/
def cborIntBytesMap : Cbor → Option (List (Nat × Bytes))
  | .map kvs => kvs.mapM (fun (kv : Cbor × Cbor) => do
      let k ← kv.1.asNat?
      let v ← kv.2.asBytes?
      pure (k, v))
  | _ => none

/-- The parsed derived proof of 3.5.8. -/
structure DerivedProof where
  baseSignature : Bytes
  publicKey : Bytes
  signatures : List Bytes
  labelMap : List (String × String)
  mandatoryIndexes : List Nat
  deriving Repr

/-- 3.5.8 parseDerivedProofValue.  Step 4 requires "a byte array of length 64; a byte array of
length 36; an array of byte arrays, each of length 64; a map of integers to byte arrays, each of
length 32; and an array of integers".  A P-256 Multikey public key (3.6.5 step 4: 0x80 0x24 and
the 33-byte compressed key) has 35 bytes; `publicKeyLength` defaults to the text's 36
(Observation 7). -/
def parseDerivedProofValueChars (proofValue : List Char) (publicKeyLength : Nat := 36) :
    Except DiError DerivedProof := do
  let decodedProofValue ← decodeUChars proofValue
  if decodedProofValue.take 3 != disclosureProofHeader then .error .PROOF_VERIFICATION_ERROR
  let some (.arr [a, b, c, d, e]) := Cbor.decode (decodedProofValue.drop 3) | .error .PROOF_VERIFICATION_ERROR
  let some baseSignature := a.asBytes? | .error .PROOF_VERIFICATION_ERROR
  let some publicKey := b.asBytes? | .error .PROOF_VERIFICATION_ERROR
  let some signatures := c.asArr?.bind (·.mapM Cbor.asBytes?) | .error .PROOF_VERIFICATION_ERROR
  let some compressed := cborIntBytesMap d | .error .PROOF_VERIFICATION_ERROR
  let some mandatoryIndexes := e.asArr?.bind (·.mapM Cbor.asNat?) | .error .PROOF_VERIFICATION_ERROR
  if baseSignature.length != 64 || publicKey.length != publicKeyLength ||
      !signatures.all (·.length == 64) || !compressed.all (·.2.length == 32) then
    .error .PROOF_VERIFICATION_ERROR
  pure { baseSignature, publicKey, signatures, labelMap := decompressLabelMap compressed, mandatoryIndexes }

def parseDerivedProofValue (proofValue : String) (publicKeyLength : Nat := 36) :
    Except DiError DerivedProof :=
  parseDerivedProofValueChars proofValue.toList publicKeyLength

def groupMatching (groups : List (String × Group)) (name : String) : List (Nat × String) :=
  ((groups.lookup name).map Group.matching).getD []

def stringArray (j : Option Json) : List String :=
  ((j.map Json.items).getD []).filterMap Json.asStr?

/-- The disclosure data of 3.5.4. -/
structure DisclosureData where
  baseSignature : Bytes
  publicKey : Bytes
  signatures : List Bytes
  labelMap : List (String × String)
  mandatoryIndexes : List Nat
  revealDocument : Option Json

/-- 3.5.4 steps 9-10: mandatory indexes relative to the combined group, and the signatures of
the selectively disclosed statements. -/
def mandatoryIndexesOf (combinedMatching mandatoryMatching : List Nat) : List Nat :=
  (combinedMatching.zipIdx.filter (fun p => mandatoryMatching.contains p.1)).map (·.2)

def filterSignatures (signatures : List Bytes) (mandatoryMatching selectiveMatching : List Nat) :
    List Bytes :=
  let rec go (fuel : Nat) (index : Nat) : List Bytes → List Bytes
    | [] => []
    | sig :: rest =>
      -- 10.3.1 "While index is in groups.mandatory.matching, increment index."
      let index := skip fuel index
      (if selectiveMatching.contains index then [sig] else []) ++ go fuel (index + 1) rest
  go (mandatoryMatching.length + 1) 0 signatures
where
  skip : Nat → Nat → Nat
    | 0, i => i
    | f + 1, i => if mandatoryMatching.contains i then skip f (i + 1) else i

/-- 3.5.4 createDisclosureData. -/
def createDisclosureData (env : EcdsaSdEnv) (document proof : Json) (selectivePointers : List String) :
    Except DiError DisclosureData := do
  -- 1.
  let some pv := strOf proof "proofValue" | .error .PROOF_GENERATION_ERROR
  let bp ← parseBaseProofValue pv
  -- 2.-3.
  let labelMapFactoryFunction := createHmacIdLabelMapFunction (env.hmac bp.hmacKey)
  -- 4.-5.
  let combinedPointers := bp.mandatoryPointers ++ selectivePointers
  let groupDefinitions := [("mandatory", bp.mandatoryPointers), ("selective", selectivePointers),
    ("combined", combinedPointers)]
  -- 6.
  let r ← canonicalizeAndGroup env document labelMapFactoryFunction groupDefinitions
  let mandatoryMatching := (groupMatching r.groups "mandatory").map (·.1)
  -- 7.-9.
  let mandatoryIndexes := mandatoryIndexesOf ((groupMatching r.groups "combined").map (·.1)) mandatoryMatching
  -- 10.
  let filteredSignatures := filterSignatures bp.signatures mandatoryMatching
    ((groupMatching r.groups "selective").map (·.1))
  -- 11.
  let revealDocument ← selectJsonLd combinedPointers document
  -- 12. "the joined |combinedGroup.deskolemizedNQuads|"
  let combinedDesk := ((r.groups.lookup "combined").map Group.deskolemizedNQuads).getD []
  let some canonicalIdMap := env.canonicalIdMap (String.join combinedDesk) | .error .PROOF_GENERATION_ERROR
  -- 13.-14.
  let verifierLabelMap := canonicalIdMap.filterMap (fun e => (r.labelMap.lookup e.1).map (e.2, ·))
  -- 15.
  pure { baseSignature := bp.baseSignature, publicKey := bp.publicKey, signatures := filteredSignatures,
         labelMap := verifierLabelMap, mandatoryIndexes, revealDocument }

/-- The curve of a Multikey-encoded proof-scoped public key (`0x8024`: P-256). -/
def curveOfMultikeyBytes (pk : Bytes) : Curve :=
  if pk.take 2 == [0x81, 0x24] then .p384 else .p256

/-- The verify data of 3.5.9. -/
structure VerifyData where
  baseSignature : Bytes
  proofHash : Bytes
  publicKey : Bytes
  signatures : List Bytes
  nonMandatory : List String
  mandatoryHash : Bytes

/-- 3.5.9 createVerifyData.  Step 1 canonicalizes "the proof options" and hashes; the proof
options are the proof without `proofValue`, with `@context` from the document (as in 3.6.4
step 4; the text does not say).  Step 8 calls "the "hashMandatory" primitive", read as 3.4.17
hashMandatoryNQuads with the curve's hash. -/
def createVerifyData (env : EcdsaSdEnv) (document proof : Json) (publicKeyLength : Nat := 36) :
    Except DiError VerifyData := do
  -- 2.
  let some pv := strOf proof "proofValue" | .error .PROOF_VERIFICATION_ERROR
  let dp ← parseDerivedProofValue pv publicKeyLength
  let c := curveOfMultikeyBytes dp.publicKey
  -- 1.
  let proofOptions := (proof.del "proofValue").set "@context" ((document.get? "@context").getD .null)
  let some canonicalProofOptions := env.base.rdfc c proofOptions | .error .PROOF_VERIFICATION_ERROR
  let proofHash := env.base.hash c (env.base.utf8 canonicalProofOptions)
  -- 3.
  let labelMapFactoryFunction := createLabelMapFunction dp.labelMap
  -- 4.
  let (_, nquads) ← labelReplacementCanonicalizeJsonLd env document labelMapFactoryFunction
  -- 5.-7.
  let indexed := nquads.zipIdx
  let mandatory := (indexed.filter (fun p => dp.mandatoryIndexes.contains p.2)).map (·.1)
  let nonMandatory := (indexed.filter (fun p => !dp.mandatoryIndexes.contains p.2)).map (·.1)
  -- 8.
  let mandatoryHash := hashMandatoryNQuads mandatory (env.base.hash c)
  -- 9.
  pure { baseSignature := dp.baseSignature, proofHash, publicKey := dp.publicKey,
         signatures := dp.signatures, nonMandatory, mandatoryHash }

/-! ## 3.6 ecdsa-sd-2023 -/

/-- The transformed document of 3.6.2. -/
structure SdTransformed where
  mandatoryPointers : List String
  mandatory : List String
  nonMandatory : List String
  hmacKey : Bytes

/-- 3.6.2 Base Proof Transformation (ecdsa-sd-2023). -/
def baseProofTransformation (env : EcdsaSdEnv) (unsecuredDocument options : Json) :
    Except DiError SdTransformed := do
  let mandatoryPointers := stringArray (options.get? "mandatoryPointers")
  -- 1.-2.
  let labelMapFactoryFunction := createHmacIdLabelMapFunction (env.hmac env.hmacKey)
  -- 3.-4.
  let r ← canonicalizeAndGroup env unsecuredDocument labelMapFactoryFunction [("mandatory", mandatoryPointers)]
  let g := (r.groups.lookup "mandatory").getD { matching := [], nonMatching := [], deskolemizedNQuads := [] }
  -- 5.-8.
  pure { mandatoryPointers, mandatory := g.matching.map (·.2), nonMandatory := g.nonMatching.map (·.2),
         hmacKey := env.hmacKey }

/-- 3.6.4 Base Proof Configuration (ecdsa-sd-2023). -/
def baseProofConfiguration (env : EcdsaSdEnv) (c : Curve) (unsecuredDocument options : Json) :
    Except DiError String := do
  configChecks "ecdsa-sd-2023" options
  let proofConfig := options.set "@context" ((unsecuredDocument.get? "@context").getD .null)
  let some canonicalProofConfig := env.base.rdfc c proofConfig | .error .PROOF_GENERATION_ERROR
  pure canonicalProofConfig

/-- The hash data of 3.6.3. -/
structure SdHashData where
  transformed : SdTransformed
  proofHash : Bytes
  mandatoryHash : Bytes

/-- 3.6.3 Base Proof Hashing (ecdsa-sd-2023).  Step 1 runs canonicalization "on
canonicalProofConfig", which is already canonical N-Quads; the canonical identifier map of
that run changes no labels, so the hash is taken of `canonicalProofConfig`. -/
def baseProofHashing (env : EcdsaSdEnv) (c : Curve) (transformedDocument : SdTransformed)
    (canonicalProofConfig : String) : SdHashData :=
  { transformed := transformedDocument,
    proofHash := env.base.hash c (env.base.utf8 canonicalProofConfig),
    mandatoryHash := hashMandatoryNQuads transformedDocument.mandatory (env.base.hash c) }

/-- 3.6.5 Base Proof Serialization (ecdsa-sd-2023): returns the serialized base proof value. -/
def baseProofSerialization (env : EcdsaSdEnv) (hashData : SdHashData) (options : Json) :
    Except DiError String := do
  -- 3. ES256 signatures with the proof-scoped key
  let signatures := hashData.transformed.nonMandatory.map
    (fun nq => env.base.ecdsaSign .p256 env.scopedPrivateKey (env.base.utf8 nq))
  -- 4.
  let publicKey := [0x80, 0x24] ++ env.scopedPublicKey
  -- 5.
  let toSign := serializeSignData hashData.proofHash publicKey hashData.mandatoryHash
  -- 6.
  let some vm := strOf options "verificationMethod" | .error .PROOF_GENERATION_ERROR
  let some (c, sk) := env.base.privateKey vm | .error .PROOF_GENERATION_ERROR
  let baseSignature := env.base.ecdsaSign c sk toSign
  -- 7.
  pure (serializeBaseProofValue baseSignature publicKey hashData.transformed.hmacKey signatures
    hashData.transformed.mandatoryPointers)

/-- 3.6.1 Create Base Proof (ecdsa-sd-2023).  Step 6 ("a base64-url-encoded Multibase value of
the proofBytes") would encode a second time the string that 3.6.5 already returns as a
`u`-prefixed Multibase value; the string is used as is. -/
def createBaseProof (env : EcdsaSdEnv) (unsecuredDocument options : Json) : Except DiError Json := do
  let some vm := strOf options "verificationMethod" | .error .PROOF_GENERATION_ERROR
  let some (c, _) := env.base.privateKey vm | .error .PROOF_GENERATION_ERROR
  let proof := options
  let proofConfig ← baseProofConfiguration env c unsecuredDocument options
  let transformedData ← baseProofTransformation env unsecuredDocument options
  let hashData := baseProofHashing env c transformedData proofConfig
  let proofValue ← baseProofSerialization env hashData options
  pure (proof.set "proofValue" (.str proofValue))

/-- 3.6.6 Add Derived Proof (ecdsa-sd-2023). -/
def addDerivedProof (env : EcdsaSdEnv) (document proof : Json) (selectivePointers : List String) :
    Except DiError Json := do
  let dd ← createDisclosureData env document proof selectivePointers
  let pv ← serializeDerivedProofValue dd.baseSignature dd.publicKey dd.signatures dd.labelMap dd.mandatoryIndexes
  let newProof := proof.set "proofValue" (.str pv)
  let some revealDocument := dd.revealDocument | .error .PROOF_GENERATION_ERROR
  pure (revealDocument.set "proof" newProof)

/-- 3.6.7 Verify Derived Proof (ecdsa-sd-2023), on a document whose `proof` member is the
disclosure proof.  As written, step 4 takes `publicKeyBytes` from the proof-scoped `publicKey`
of the proof, and step 7 checks the base signature with it; the verification method of the
proof is never retrieved (Observation 24). -/
def verifyDerivedProof (env : EcdsaSdEnv) (document : Json) (publicKeyLength : Nat := 36) :
    Except DiError CsVerificationResult := do
  let proof := (document.get? "proof").getD .null
  -- 1.
  let unsecuredDocument := document.del "proof"
  -- 2.
  let vd ← createVerifyData env unsecuredDocument proof publicKeyLength
  -- 3.
  if vd.signatures.length != vd.nonMandatory.length then .error .PROOF_VERIFICATION_ERROR
  -- 4.
  let publicKeyBytes := vd.publicKey.drop 2
  let c := curveOfMultikeyBytes vd.publicKey
  -- 5.
  let toVerify := serializeSignData vd.proofHash vd.publicKey vd.mandatoryHash
  -- 6.-7.
  let verified := env.base.ecdsaVerify c publicKeyBytes toVerify vd.baseSignature
  -- 8.
  let verified := verified && (vd.signatures.zip vd.nonMandatory).all
    (fun p => env.base.ecdsaVerify c publicKeyBytes (env.base.utf8 p.2) p.1)
  -- 9.
  pure { verified, verifiedDocument := if verified then some unsecuredDocument else none }

/-- 3.1 with step 5 filled in. -/
def ecdsaSdInstance (env : EcdsaSdEnv) : CryptosuiteInstance :=
  { createProof := some (createBaseProof env), verifyProof := some (fun d => verifyDerivedProof env d) }

def ecdsaInstantiateAll (env : EcdsaSdEnv) (options : Json) : CryptosuiteInstance :=
  ecdsaInstantiate env.base (ecdsaSdInstance env) options

/-- Observation 24: the result of Verify Derived Proof does not depend on how verification
methods are retrieved, nor on which key the verification method names. -/
theorem verifyDerivedProof_ignores_retrieval (env : EcdsaSdEnv) (r : String → String → Except CidError Json)
    (d : Json) (n : Nat) :
    verifyDerivedProof { env with base := { env.base with retrieve := r } } d n = verifyDerivedProof env d n := rfl

end Owl2Verify.SemWeb.Full.VcDataIntegrity
