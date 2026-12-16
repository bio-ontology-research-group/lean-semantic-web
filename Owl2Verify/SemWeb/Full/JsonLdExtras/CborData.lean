import Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.CborData

  CBOR-LD 1.0, W3C Working Draft 1 December 2026 (https://www.w3.org/TR/cbor-ld-10/), part 1:

  * CBOR data items (RFC 8949) as a datatype `Cbor`, with byte-level encoding (preferred
    serialization: shortest argument) and decoding (definite lengths);
  * §6 the extended internal representation `IR` (adds byte sequences, any map keys), §6.1
    parsing CBOR into it and §6.2 serializing it to CBOR, binary floating point decoded exactly
    and encoded exactly when the number is representable (rounding is a PARAMETER);
  * §5 the CBOR tag 0xCB1D, §5.1 registry entries and §5.1.1 registration ranges;
  * §4 processing models, §4.2.1 the codec identifier table;
  * §7.6 the CBOR tag structure algorithms.

  The UTF-8 decoder is the one of `YamlLd` (`decodeUtf8`).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.Cbor

open Owl2Verify.SemWeb.Full.JsonLdExtras
open Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd (decodeUtf8)

/-! ## CBOR data items -/

/-- RFC 8949 data items: major types 0-7.  `nint n` is the negative integer `-1 - n`;
`simple n` the major-type-7 simple values (20 false, 21 true, 22 null, ...); `float w bits`
a major-type-7 float of width `w` ∈ {16, 32, 64} with its IEEE 754 bit pattern. -/
inductive Cbor where
  | uint (n : Nat)
  | nint (n : Nat)
  | bytes (bs : List Nat)
  | text (s : String)
  | arr (xs : List Cbor)
  | map (kvs : List (Cbor × Cbor))
  | tag (t : Nat) (x : Cbor)
  | simple (n : Nat)
  | float (width : Nat) (bits : Nat)
  deriving Repr, Inhabited

/-- Big-endian bytes of `n` in exactly `k` bytes. -/
def beBytes : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => beBytes k (n / 256) ++ [n % 256]

/-- Big-endian value of a byte list. -/
def beVal (bs : List Nat) : Nat := bs.foldl (fun a b => a * 256 + b) 0

/-- RFC 8949 §3 / §4.2.1 the head of a data item with the shortest argument encoding. -/
def head (major arg : Nat) : List Nat :=
  if arg < 24 then [major * 32 + arg]
  else if arg < 256 then [major * 32 + 24, arg]
  else if arg < 65536 then (major * 32 + 25) :: beBytes 2 arg
  else if arg < 4294967296 then (major * 32 + 26) :: beBytes 4 arg
  else (major * 32 + 27) :: beBytes 8 arg

/-- UTF-8 encoding of one character. -/
def utf8Char (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- UTF-8 encoding of a string. -/
def utf8 (s : String) : List Nat := s.toList.flatMap utf8Char

mutual
/-- Encode a data item (definite lengths, shortest heads). -/
def Cbor.encode : Cbor → List Nat
  | .uint n => head 0 n
  | .nint n => head 1 n
  | .bytes bs => head 2 bs.length ++ bs
  | .text s => head 3 (utf8 s).length ++ utf8 s
  | .arr xs => head 4 xs.length ++ Cbor.encodeL xs
  | .map kvs => head 5 kvs.length ++ Cbor.encodeM kvs
  | .tag t x => head 6 t ++ Cbor.encode x
  | .simple n => if n < 24 then [0xE0 + n] else [0xF8, n]
  | .float 16 b => 0xF9 :: beBytes 2 b
  | .float 32 b => 0xFA :: beBytes 4 b
  | .float _ b => 0xFB :: beBytes 8 b
/-- Items of an array. -/
def Cbor.encodeL : List Cbor → List Nat
  | [] => []
  | x :: xs => Cbor.encode x ++ Cbor.encodeL xs
/-- Pairs of a map. -/
def Cbor.encodeM : List (Cbor × Cbor) → List Nat
  | [] => []
  | (k, v) :: kvs => Cbor.encode k ++ Cbor.encode v ++ Cbor.encodeM kvs
end

/-- Read a head: major type, additional information, argument, rest.  Indefinite lengths
(additional information 31) and the reserved values 28-30 are not supported (`none`). -/
def readHead : List Nat → Option (Nat × Nat × Nat × List Nat)
  | [] => none
  | ib :: rest =>
    let major := ib / 32
    let ai := ib % 32
    if ai < 24 then some (major, ai, ai, rest)
    else if ai = 24 then (if rest.length ≥ 1 then some (major, ai, beVal (rest.take 1), rest.drop 1) else none)
    else if ai = 25 then (if rest.length ≥ 2 then some (major, ai, beVal (rest.take 2), rest.drop 2) else none)
    else if ai = 26 then (if rest.length ≥ 4 then some (major, ai, beVal (rest.take 4), rest.drop 4) else none)
    else if ai = 27 then (if rest.length ≥ 8 then some (major, ai, beVal (rest.take 8), rest.drop 8) else none)
    else none

mutual
/-- Decode one data item (fuel bounds the number of items read). -/
def Cbor.decode : Nat → List Nat → Option (Cbor × List Nat)
  | 0, _ => none
  | f + 1, bs =>
    match readHead bs with
    | none => none
    | some (major, ai, arg, rest) =>
      if major = 0 then some (.uint arg, rest)
      else if major = 1 then some (.nint arg, rest)
      else if major = 2 then
        (if rest.length ≥ arg then some (.bytes (rest.take arg), rest.drop arg) else none)
      else if major = 3 then
        (if rest.length ≥ arg then
          (decodeUtf8 (rest.take arg)).map (fun cs => (.text (String.ofList cs), rest.drop arg))
         else none)
      else if major = 4 then
        (Cbor.decodeItems f arg rest).map (fun p => (.arr p.1, p.2))
      else if major = 5 then
        (Cbor.decodePairs f arg rest).map (fun p => (.map p.1, p.2))
      else if major = 6 then
        (Cbor.decode f rest).map (fun p => (.tag arg p.1, p.2))
      else
        if ai < 24 then some (.simple ai, rest)
        else if ai = 24 then some (.simple arg, rest)
        else if ai = 25 then some (.float 16 arg, rest)
        else if ai = 26 then some (.float 32 arg, rest)
        else some (.float 64 arg, rest)
/-- Decode `k` items. -/
def Cbor.decodeItems : Nat → Nat → List Nat → Option (List Cbor × List Nat)
  | _, 0, r => some ([], r)
  | 0, _ + 1, _ => none
  | f + 1, k + 1, r => match Cbor.decode f r with
    | some (x, r1) => (Cbor.decodeItems f k r1).map (fun p => (x :: p.1, p.2))
    | none => none
/-- Decode `k` key/value pairs. -/
def Cbor.decodePairs : Nat → Nat → List Nat → Option (List (Cbor × Cbor) × List Nat)
  | _, 0, r => some ([], r)
  | 0, _ + 1, _ => none
  | f + 1, k + 1, r => match Cbor.decode f r with
    | some (x, r1) => match Cbor.decode f r1 with
      | some (y, r2) => (Cbor.decodePairs f k r2).map (fun p => ((x, y) :: p.1, p.2))
      | none => none
    | none => none
end

/-- Decode a whole byte sequence as one item. -/
def Cbor.decodeAll (bs : List Nat) : Option Cbor :=
  match Cbor.decode (2 * bs.length + 2) bs with
  | some (x, []) => some x
  | _ => none

/-! ## §6 Internal representation -/

/-- §6 "In addition to arrays, maps, strings, numbers, booleans, and nulls, this specification
uses byte sequences.  ... CBOR allows values of any type to be keys of a map". -/
inductive IR where
  | null
  | bool (b : Bool)
  | num (n : Num)
  | str (s : String)
  | bytes (bs : List Nat)
  | arr (xs : List IR)
  | map (kvs : List (IR × IR))
  deriving Repr, Inhabited

mutual
/-- Equality test. -/
def IR.beq : IR → IR → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => decide (a = b)
  | .str a, .str b => decide (a = b)
  | .bytes a, .bytes b => decide (a = b)
  | .arr a, .arr b => IR.beqL a b
  | .map a, .map b => IR.beqM a b
  | _, _ => false
/-- Lists. -/
def IR.beqL : List IR → List IR → Bool
  | [], [] => true
  | x :: xs, y :: ys => IR.beq x y && IR.beqL xs ys
  | _, _ => false
/-- Maps. -/
def IR.beqM : List (IR × IR) → List (IR × IR) → Bool
  | [], [] => true
  | (k, x) :: xs, (l, y) :: ys => IR.beq k l && IR.beq x y && IR.beqM xs ys
  | _, _ => false
end

instance : BEq IR := ⟨IR.beq⟩

/-- Look a key up in a map. -/
def IR.lookup (kvs : List (IR × IR)) (k : IR) : Option IR :=
  (kvs.find? (fun p => IR.beq p.1 k)).map (·.2)

/-- Set (replace or append) a key in a map. -/
def IR.setKey (kvs : List (IR × IR)) (k v : IR) : List (IR × IR) :=
  if kvs.any (fun p => IR.beq p.1 k) then kvs.map (fun p => if IR.beq p.1 k then (k, v) else p)
  else kvs ++ [(k, v)]

/-- An integer value. -/
def IR.int (i : Int) : IR := .num (Num.ofInt i)

/-- The integer of a number with no fractional part. -/
def IR.toInt? : IR → Option Int
  | .num n => n.toInt?
  | _ => none

mutual
/-- JSON as internal representation (map keys become strings). -/
def IR.ofJson : Json → IR
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr (IR.ofJsonL xs)
  | .obj kvs => .map (IR.ofJsonO kvs)
/-- Lists. -/
def IR.ofJsonL : List Json → List IR
  | [] => []
  | x :: xs => IR.ofJson x :: IR.ofJsonL xs
/-- Entries. -/
def IR.ofJsonO : List (String × Json) → List (IR × IR)
  | [] => []
  | (k, v) :: kvs => (.str k, IR.ofJson v) :: IR.ofJsonO kvs
end

mutual
/-- §6 "the output of the 7.1.2 CBOR-LD to JSON-LD Decoding Algorithm will never contain any of
these extensions": back to JSON, failing on byte sequences and non-string keys. -/
def IR.toJson : IR → Option Json
  | .null => some .null
  | .bool b => some (.bool b)
  | .num n => some (.num n)
  | .str s => some (.str s)
  | .bytes _ => none
  | .arr xs => (IR.toJsonL xs).map .arr
  | .map kvs => (IR.toJsonM kvs).map .obj
/-- Lists. -/
def IR.toJsonL : List IR → Option (List Json)
  | [] => some []
  | x :: xs => match IR.toJson x, IR.toJsonL xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none
/-- Maps. -/
def IR.toJsonM : List (IR × IR) → Option (List (String × Json))
  | [] => some []
  | (.str k, v) :: kvs => match IR.toJson v, IR.toJsonM kvs with
    | some y, some ys => some ((k, y) :: ys)
    | _, _ => none
  | _ :: _ => none
end

/-! ### IEEE 754 binary floating point (exact) -/

/-- Exact value of a binary float `sign, exponent field, fraction field` with `eb` exponent
bits and `fb` fraction bits; `none` for infinities and NaN.  The value `m × 2^k` is an exact
decimal (`m × 5^-k × 10^k` for negative `k`). -/
def floatValue (eb fb bits : Nat) : Option Num :=
  let frac := bits % 2 ^ fb
  let ex := (bits / 2 ^ fb) % 2 ^ eb
  let sign := bits / 2 ^ (fb + eb)
  let bias : Int := 2 ^ (eb - 1) - 1
  if ex = 2 ^ eb - 1 then none else
  let (m, k) : Nat × Int :=
    if ex = 0 then (frac, 1 - bias - fb) else (frac + 2 ^ fb, (ex : Int) - bias - fb)
  let mi : Int := if sign = 1 then -(m : Int) else m
  if k ≥ 0 then some (Num.mk' (mi * 2 ^ k.toNat) 0)
  else some (Num.mk' (mi * 5 ^ (-k).toNat) k)

/-- The float's value for a CBOR width. -/
def floatOf (w bits : Nat) : Option Num :=
  if w = 16 then floatValue 5 10 bits
  else if w = 32 then floatValue 8 23 bits
  else floatValue 11 52 bits

/-- Exact binary form of a decimal: `some (m, k)` with value `m × 2^k`, `m` odd or 0. -/
def dyadic (n : Num) : Option (Int × Int) :=
  if n.e ≥ 0 then some (n.m * 10 ^ n.e.toNat, 0)
  else
    let k := (-n.e).toNat
    if n.m % (5 ^ k : Int) = 0 then some (n.m / 5 ^ k, -(k : Int)) else none

/-- Remove factors of two (fuel = bit length bound). -/
def oddPart : Nat → Nat → Int → Nat × Int
  | 0, m, k => (m, k)
  | f + 1, m, k => if m ≠ 0 ∧ m % 2 = 0 then oddPart f (m / 2) (k + 1) else (m, k)

/-- Number of binary digits. -/
def bitLen : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else 1 + bitLen f (n / 2)

/-- Encode `|value| = m × 2^k` (m odd) exactly as a normal binary float with `eb`/`fb` bits,
if possible (subnormals not attempted). -/
def floatBits (eb fb : Nat) (neg : Bool) (m : Nat) (k : Int) : Option Nat :=
  if m = 0 then some (if neg then 2 ^ (eb + fb) else 0) else
  let L := bitLen (m + 1) m
  if L > fb + 1 then none else
  let e : Int := k + L - 1  -- value = 1.xxx × 2^e
  let bias : Int := 2 ^ (eb - 1) - 1
  let ef : Int := e + bias
  if ef < 1 ∨ ef ≥ 2 ^ eb - 1 then none else
  let frac := (m * 2 ^ (fb + 1 - L)) % 2 ^ fb
  some ((if neg then 2 ^ (eb + fb) else 0) + ef.toNat * 2 ^ fb + frac)

/-- §6.2 "Preferably, the shortest exact floating-point representation is used": the first of
half, single, double precision that represents the number exactly. -/
def exactFloat (n : Num) : Option Cbor :=
  match dyadic n with
  | none => none
  | some (m, k) =>
    let (mo, ko) := oddPart (m.natAbs + 1) m.natAbs k
    let neg := decide (m < 0)
    match floatBits 5 10 neg mo ko with
    | some b => some (.float 16 b)
    | none => match floatBits 8 23 neg mo ko with
      | some b => some (.float 32 b)
      | none => (floatBits 11 52 neg mo ko).map (.float 64 ·)

/-- PARAMETER: rounding of a number that no binary float represents exactly (for instance 0.1)
to an IEEE double bit pattern (ECMAScript number semantics). -/
abbrev RoundDouble := Num → Nat

/-- Errors of CBOR-LD processing: the named errors of §7, plus the unnamed ones. -/
inductive CErr where
  | ERR_INVALID_PAYLOAD_STRUCTURE
  | ERR_UNKNOWN_CBORLD_TERM_ID
  | ERR_INVALID_ENCODED_CONTEXT
  | ERR_PROTECTED_TERM_REDEFINITION
  | ERR_UNDEFINED_COMPRESSED_CONTEXT
  | ERR_UNKNOWN_COMPRESSED_VALUE
  | ERR_UNSUPPORTED_JSON_TYPE
  | ERR_NON_CBOR_LD_TAG
  /-- §6.1 "Any other data item is not representable ... should raise an error". -/
  | notRepresentable
  /-- 7.5.3.6.1 "If rest cannot be parsed as a valid UUID, an error is thrown". -/
  | invalidUuid
  /-- A context could not be fetched (document loader failure). -/
  | loadContextFailed
  /-- CBOR bytes could not be decoded. -/
  | malformedCbor
  /-- Registry entry not found. -/
  | unknownRegistryEntry
  /-- Recursion fuel exhausted. -/
  | tooDeep
  deriving DecidableEq, Repr

mutual
/-- §6.1 Parsing CBOR into the internal representation: major types 0/1 "parsed as the
equivalent number" (exactly: the precision loss for |n| ≥ 2^53 is not modelled), 2 byte
sequence, 3 string, 4 array, 5 map, 7 with additional value 20/21/22 false/true/null, 25-27
a number when "neither NaN nor infinite"; "Any other data item is not representable in the
internal representation, and should raise an error" (tags included). -/
def parseItem : Cbor → Except CErr IR
  | .uint n => .ok (.num (Num.ofInt n))
  | .nint n => .ok (.num (Num.ofInt (-1 - (n : Int))))
  | .bytes bs => .ok (.bytes bs)
  | .text s => .ok (.str s)
  | .arr xs => match parseItemL xs with
    | .ok vs => .ok (.arr vs)
    | .error e => .error e
  | .map kvs => match parseItemM kvs with
    | .ok vs => .ok (.map vs)
    | .error e => .error e
  | .tag _ _ => .error .notRepresentable
  | .simple n =>
    if n = 20 then .ok (.bool false) else if n = 21 then .ok (.bool true)
    else if n = 22 then .ok .null else .error .notRepresentable
  | .float w b => match floatOf w b with
    | some n => .ok (.num n)
    | none => .error .notRepresentable
/-- Lists. -/
def parseItemL : List Cbor → Except CErr (List IR)
  | [] => .ok []
  | x :: xs => match parseItem x, parseItemL xs with
    | .ok v, .ok vs => .ok (v :: vs)
    | .error e, _ => .error e
    | _, .error e => .error e
/-- Maps. -/
def parseItemM : List (Cbor × Cbor) → Except CErr (List (IR × IR))
  | [] => .ok []
  | (k, v) :: kvs => match parseItem k, parseItem v, parseItemM kvs with
    | .ok k', .ok v', .ok vs => .ok ((k', v') :: vs)
    | .error e, _, _ => .error e
    | _, .error e, _ => .error e
    | _, _, .error e => .error e
end

mutual
/-- §6.2 Serializing the internal representation in CBOR: null/booleans as simple values 22,
20, 21; safe integers as major type 0/1 (shortest form, by `head`); other numbers as floats
(shortest exact, else the rounding parameter); strings as text strings; byte sequences as byte
strings; arrays and maps recursively. -/
def serializeIR (rd : RoundDouble) : IR → Cbor
  | .null => .simple 22
  | .bool b => if b then .simple 21 else .simple 20
  | .num n => match n.safeInt? with
    | some i => if i ≥ 0 then .uint i.toNat else .nint (-1 - i).toNat
    | none => (exactFloat n).getD (.float 64 (rd n))
  | .str s => .text s
  | .bytes bs => .bytes bs
  | .arr xs => .arr (serializeIRL rd xs)
  | .map kvs => .map (serializeIRM rd kvs)
/-- Lists. -/
def serializeIRL (rd : RoundDouble) : List IR → List Cbor
  | [] => []
  | x :: xs => serializeIR rd x :: serializeIRL rd xs
/-- Maps. -/
def serializeIRM (rd : RoundDouble) : List (IR × IR) → List (Cbor × Cbor)
  | [] => []
  | (k, v) :: kvs => (serializeIR rd k, serializeIR rd v) :: serializeIRM rd kvs
end

/-! ## §5 CBOR tags, §5.1 registry, §4 processing models -/

/-- §5 "The CBOR tag 0xCB1D (tag value 51997)". -/
def cborLdTag : Nat := 51997

/-- §5.1 typeTables: "a collection of registry dictionaries ... identified by a type table
type"; or the string "callerProvidedTable" ("a Type Table is required which is not globally
defined"). -/
inductive TypeTables where
  | tables (ts : List (String × List (String × Nat)))
  | callerProvidedTable
  deriving Repr, DecidableEq

/-- §4.2 a processing model: `semanticCompression` (absent = true) and `codecs` (a map from a
type, or the reserved `url`, to a codec identifier; absent = no codecs for a custom model). -/
structure ProcessingModel where
  semanticCompression : Option Bool
  codecs : Option (List (String × String))
  deriving Repr, DecidableEq

/-- §5.1 A CBOR-LD Registry Entry. -/
structure RegistryEntry where
  id : Nat
  useCase : String
  typeTables : TypeTables
  processingModel : Option ProcessingModel
  provisional : Bool
  deriving Repr, DecidableEq

/-- §4.2.1 the codec identifiers of this specification and the types they are bound to in the
default processing model. -/
def defaultCodecs : List (String × String) :=
  [("url", "url"), ("http://www.w3.org/2001/XMLSchema#date", "xsd-date"),
   ("http://www.w3.org/2001/XMLSchema#dateTime", "xsd-date-time"),
   ("https://w3id.org/security#multibase", "multibase")]

/-- §4.1 / §4.2: the effective semantic-compression flag and codec map of an entry.
"A CBOR-LD Registry Entry that does not specify a processingModel uses the default processing
model"; "semanticCompression ... When absent, its value is true"; "When codecs is absent and
the default processing model is not in use, no generic typed-value codecs are applied." -/
def effectiveModel (pm : Option ProcessingModel) : Bool × List (String × String) :=
  match pm with
  | none => (true, defaultCodecs)
  | some m => (m.semanticCompression.getD true, m.codecs.getD [])

/-- §4.2.2 "A registry entry MAY omit the processingModel member entirely and obtain identical
behavior" (Example 1 is the default model). -/
theorem example1_default :
    effectiveModel (some ⟨some true, some defaultCodecs⟩) = effectiveModel none := rfl

/-- §5.1.1 registration ranges. -/
inductive RegRange where
  | reserved
  | specificationRequired
  | firstComeFirstServed
  deriving DecidableEq, Repr

/-- §5.1.1 "0–255: Reserved; 256–65,535: Specification required; 65,536+: First come, first
served". -/
def regRange (id : Nat) : RegRange :=
  if id ≤ 255 then .reserved else if id ≤ 65535 then .specificationRequired
  else .firstComeFirstServed

/-- §5.1.1 a registration request: "must be in the form of pull requests ... must include: the
registry entry ID requested, the use case for the registry entry, a .yml file added to the
tables directory, with the Registry Entry ID requested as the filename"; for 256–65,535 "a mature
specification or standard document from a recognized standards developing organization (SDO)
must be provided alongside the request". -/
structure RegistrationRequest where
  id : Nat
  useCase : String
  viaPullRequest : Bool
  tablesFileName : String
  sdoDocument : Option String

/-- §5.1.1 the request satisfies the stated form.  `acceptable` is the delegated judgement
"similar criteria to how the W3C evaluates organizations and documents for allowing or
disallowing normative reference from a W3C standard"; IDs 0–255 are reserved, so not
requestable. -/
def RegistrationRequest.Ok (acceptable : String → Prop) (r : RegistrationRequest) : Prop :=
  r.viaPullRequest = true ∧ r.useCase ≠ "" ∧ r.tablesFileName = toString r.id ++ ".yml" ∧
  regRange r.id ≠ .reserved ∧
  (regRange r.id = .specificationRequired → ∃ d, r.sdoDocument = some d ∧ acceptable d)

/-- §5.1.1 "These requests will undergo expert review before allocation" (256–65,535);
requests for 65,536 and above "will be merged ... without additional review". -/
def RegistrationRequest.NeedsExpertReview (r : RegistrationRequest) : Prop :=
  regRange r.id = .specificationRequired

/-- §5.1 well-formedness of an entry: "Registry Entry ID: A positive integer" (Observation 9 on
the range 0-255). -/
def RegistryEntry.WF (e : RegistryEntry) : Prop := e.id > 0

instance (e : RegistryEntry) : Decidable e.WF := inferInstanceAs (Decidable (e.id > 0))

/-- A registry: entries with distinct identifiers. -/
def RegistryWF (reg : List RegistryEntry) : Prop :=
  (reg.map (·.id)).Nodup ∧ ∀ e ∈ reg, e.WF

instance (reg : List RegistryEntry) : Decidable (RegistryWF reg) := by
  unfold RegistryWF; infer_instance

/-- Look an entry up. -/
def findEntry (reg : List RegistryEntry) (id : Nat) : Option RegistryEntry :=
  reg.find? (fun e => e.id = id)

/-! ## §7.6 CBOR tag processing -/

/-- §7.6.1 Get CBOR Tag Structure: "Set registryEntryBytes to the CBOR encoding of
registryEntryID. Set prefix to the result of appending registryEntryBytes to the end of the
bytestring 0xD9CB1D82." -/
def tagPrefix (registryEntryId : Nat) : List Nat :=
  [0xD9, 0xCB, 0x1D, 0x82] ++ (Cbor.uint registryEntryId).encode

/-- The prefix is the CBOR head of `tag(51997, [registryEntryId, ...])`. -/
theorem tagPrefix_head (id : Nat) :
    tagPrefix id = head 6 cborLdTag ++ head 4 2 ++ (Cbor.uint id).encode := by
  simp [tagPrefix, head, cborLdTag, beBytes]

/-- §7.6.2 Get Registry Entry ID: "If the CBOR tag on cborldbytes is not 0xCB1D ... throw an
ERR_NON_CBOR_LD_TAG error. If the tagged item is not an array of two elements where the first
is a CBOR integer, throw an ERR_INVALID_PAYLOAD_STRUCTURE error."  The suffix is returned as
the second element (a data item; Observation 21). -/
def getRegistryEntryId (bs : List Nat) : Except CErr (Nat × Cbor) :=
  match Cbor.decodeAll bs with
  | none => .error .malformedCbor
  | some (.tag t x) =>
    if t ≠ cborLdTag then .error .ERR_NON_CBOR_LD_TAG else
    match x with
    | .arr [.uint id, payload] => .ok (id, payload)
    | _ => .error .ERR_INVALID_PAYLOAD_STRUCTURE
  | some _ => .error .ERR_NON_CBOR_LD_TAG

end Owl2Verify.SemWeb.Full.JsonLdExtras.Cbor
