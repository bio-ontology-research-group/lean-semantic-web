/-!
  Owl2Verify.SemWeb.Full.Hdt.Control

  Binary RDF Representation for Publication and Exchange (HDT), W3C Member Submission
  30 March 2011, sections 2, 3 (introduction), 3.1, 3.2 (all subsections), 4 and 5.

  * Section 2: HDT processors, encoders, decoders, core data, body (`CoreData`, `Processor`).
  * Section 3.1: the optional Header, kept as an abstract parameter (`Header`).
  * Section 3.2: Control Information as a structure (`ControlInfo`), with a bit-level
    serialiser and parser: HDT Cookie (3.2.1), HDT Format Version (3.2.2), the three
    Component Distinguishing Bits (3.2.3), the presence bit and the HDT Options with the final
    `$END` (3.2.4); the option table, the default codifications and formats, the precedence of
    options over the Header over the defaults, and the naming rules for user defined
    properties.
  * Section 4: the identifiers; Section 5: media types.

  Modelling choices (the document does not fix them; see the coverage file):
  * bits are written most significant first; there is no padding between the fields;
  * the option text is written one octet per character (ASCII), and a property name contains
    no `:` and a value no `;` (no escaping is defined).
-/

namespace Owl2Verify.SemWeb.Full.Hdt

/-! ## Bits and octets -/

/-- A bit sequence, most significant bit first. -/
abbrev Bits := List Bool

/-- Value of a bit sequence read most significant bit first. -/
def bitsToNat (l : Bits) : Nat := l.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- `w`-bit unsigned big-endian representation of `n` (the low `w` bits of `n`). -/
def natToBits : Nat → Nat → Bits
  | 0, _ => []
  | w + 1, n => natToBits w (n / 2) ++ [n % 2 == 1]

theorem natToBits_length (w n : Nat) : (natToBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [natToBits, ih]

theorem bitsToNat_append_bit (l : Bits) (b : Bool) :
    bitsToNat (l ++ [b]) = 2 * bitsToNat l + (if b then 1 else 0) := by
  simp [bitsToNat, List.foldl_append]

/-- Reading back a `w`-bit field gives the value modulo `2^w`. -/
theorem bitsToNat_natToBits (w n : Nat) : bitsToNat (natToBits w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ w ih =>
    rw [natToBits, bitsToNat_append_bit, ih]
    have h : n % (2 * 2 ^ w) = n % 2 + 2 * (n / 2 % 2 ^ w) := Nat.mod_mul
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, h]
    have h2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
    cases hb : n % 2 == 1 with
    | true =>
      have : n % 2 = 1 := by simpa using hb
      simp [this]; omega
    | false =>
      have : n % 2 = 0 := by
        have : n % 2 ≠ 1 := by simpa using hb
        omega
      simp [this]

/-- Corollary: a value below `2^w` survives a `w`-bit field. -/
theorem bitsToNat_natToBits_of_lt (w n : Nat) (h : n < 2 ^ w) :
    bitsToNat (natToBits w n) = n := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt h]

/-- An octet holding the code of a character (ASCII). -/
def charToOctet (c : Char) : Bits := natToBits 8 c.toNat

/-- Characters written one octet each. -/
def charsToBits (l : List Char) : Bits := l.flatMap charToOctet

/-- Read one octet as a character. -/
def readOctet : Bits → Option (Char × Bits)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      some (Char.ofNat (bitsToNat [b0, b1, b2, b3, b4, b5, b6, b7]), rest)
  | _ => none

/-- Read `k` characters. -/
def readChars : Nat → Bits → Option (List Char × Bits)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
      let (c, bs') ← readOctet bs
      let (cs, bs'') ← readChars k bs'
      pure (c :: cs, bs'')

/-! ## Section 2. Basic concepts -/

/-- 2: "A program module called an HDT processor ... is used by application programs to
encode their data into HDT core data and/or to decode HDT core data". The two roles. -/
inductive ProcessorRole where
  /-- 2: "HDT encoder". -/
  | encoder
  /-- 2: "HDT decoder". -/
  | decoder
  deriving DecidableEq, Repr

/-- 2: an HDT processor, parametric in the RDF data `G` and the core data `C` it works on.
A processor may play one role or both ("and/or"). -/
structure Processor (G C : Type) where
  /-- The encoder role, if present. -/
  encode : Option (G → C)
  /-- The decoder role, if present. -/
  decode : Option (C → Option G)

/-- 2: the roles a processor plays. -/
def Processor.roles {G C : Type} (p : Processor G C) : List ProcessorRole :=
  (if p.encode.isSome then [ProcessorRole.encoder] else []) ++
  (if p.decode.isSome then [ProcessorRole.decoder] else [])

/-- 2: "whether it is software or hardware ... encode ... and/or ... decode": at least one
role. -/
def Processor.WF {G C : Type} (p : Processor G C) : Prop := p.roles ≠ []

/-- 2 (Figure 2): "the HDT decoder SHOULD provide the consumer with distinct access
possibilities, such as getting the original full RDF document, querying over the data or
several management operations". The access possibilities, as a list of named operations. -/
inductive AccessPossibility where
  | fullDocument
  | querying
  | management (name : String)
  deriving DecidableEq, Repr

/-! ## Section 3.1. Header -/

/-- 3.1: "The Header is an optional component containing metadata ... If the additional Header
component exists, it SHOULD be an RDF graph"; 3 / 3.1: VoID or an extension of VoID is
"strongly RECOMMENDED". The Header is kept abstract: an optional RDF graph `Γ` (the RDF model
and VoID are other specifications), plus the key/value information it gives about the
options of the core data (3.2.4: "If the Header component is present and it informs about such
information, their values override the default ones"). -/
structure Header (Γ : Type) where
  /-- The metadata, as an RDF graph when it is one (SHOULD). -/
  graph : Option Γ
  /-- The option values (codification, format, user defined properties) the Header informs
  about, read out of the metadata by some means the document does not specify. -/
  informs : List (String × String)

/-- 3.1 SHOULD: the Header is an RDF graph. -/
def Header.IsRdf {Γ : Type} (h : Header Γ) : Prop := h.graph.isSome

/-! ## Section 3.2.3. HDT Component Distinguishing Bits -/

/-- 3.2.3: "The combination of the first two bits identifies the information below the HDT
Control Information": 01 Dictionary, 10 Triples, 11 both, 00 Reserved. -/
inductive Component where
  | dictionary
  | triples
  | both
  | reserved
  deriving DecidableEq, Repr

/-- 3.2.3 table: the first and second bits of each component. -/
def Component.bits : Component → Bool × Bool
  | .dictionary => (false, true)
  | .triples => (true, false)
  | .both => (true, true)
  | .reserved => (false, false)

/-- 3.2.3 table, read backwards. -/
def Component.ofBits : Bool → Bool → Component
  | false, true => .dictionary
  | true, false => .triples
  | true, true => .both
  | false, false => .reserved

theorem Component.ofBits_bits (c : Component) : Component.ofBits c.bits.1 c.bits.2 = c := by
  cases c <;> rfl

/-- 3.2.3: "When both Dictionary and Triples Component, i.e. HDT core data follow the Control
Information." Whether a component carries dictionary information. -/
def Component.hasDictionary : Component → Bool
  | .dictionary | .both => true
  | _ => false

/-- Whether a component carries triples information. -/
def Component.hasTriples : Component → Bool
  | .triples | .both => true
  | _ => false

/-! ## Section 3.2.1. HDT Cookie -/

/-- 3.2.1: "The four byte field consists of four characters '$', 'H', 'D' and 'T' in that
order, each represented as an ASCII octet". -/
def cookieChars : List Char := ['$', 'H', 'D', 'T']

/-- 3.2.1: the cookie as 32 bits. -/
def cookieBits : Bits := charsToBits cookieChars

theorem cookie_codes : cookieChars.map Char.toNat = [36, 72, 68, 84] := by decide

theorem cookieBits_length : cookieBits.length = 32 := by decide

/-! ## Section 3.2.2. HDT Format Version -/

/-- 3.2.2: "The HDT format version number corresponding with this document is 1 (one)." -/
def thisVersion : Nat := 1

/-- 3.2.2: "The version is a sequence of one or more 4-bit unsigned integers. The first bit set
to 1 indicates that the next 4-bits must be read. The version number is determined by summing
each sequence of 4-bit unsigned integers and adding 1 (one)." Value of a nibble sequence (the
table's examples show that the flag bit is part of the summed value: 1000 0000 is 9). -/
def versionOfNibbles (ns : List Nat) : Nat := ns.foldl (· + ·) 0 + 1

/-- 3.2.2: a nibble sequence is well formed when every nibble but the last has its first bit
set and the last has it clear. -/
def nibblesWF : List Nat → Bool
  | [] => false
  | [n] => n < 8
  | n :: m :: rest => 8 ≤ n && n < 16 && nibblesWF (m :: rest)

/-- Reading the version field: nibbles are read while the first bit is set. Fuel is the
length of the input (each step consumes four bits). -/
def readVersionNibbles : Nat → Bits → Option (List Nat × Bits)
  | 0, _ => none
  | fuel + 1, b0 :: b1 :: b2 :: b3 :: rest =>
      let n := bitsToNat [b0, b1, b2, b3]
      if b0 then do
        let (ns, rest') ← readVersionNibbles fuel rest
        pure (n :: ns, rest')
      else some ([n], rest)
  | _ + 1, _ => none

/-- 3.2.2: read the version number. -/
def readVersion (bs : Bits) : Option (Nat × Bits) := do
  let (ns, rest) ← readVersionNibbles bs.length bs
  pure (versionOfNibbles ns, rest)

/-- An encoding of version `v ≥ 1` as nibbles, matching every row of the 3.2.2 table: `v - 1`
if it is at most 7, otherwise the nibble 1000 followed by the encoding of `v - 8`. The
document gives no encoder; this is the one consistent with its examples. -/
def versionNibblesAux : Nat → Nat → List Nat
  | 0, v => [v - 1]
  | f + 1, v => if v ≤ 8 then [v - 1] else 8 :: versionNibblesAux f (v - 8)

/-- The version nibbles (structural recursion with fuel `v`, enough since each step lowers the
value by 8). -/
def versionNibbles (v : Nat) : List Nat := versionNibblesAux v v

/-- Nibbles as bits. -/
def nibblesToBits (ns : List Nat) : Bits := ns.flatMap (natToBits 4)

/-- The version field of version `v`. -/
def versionBits (v : Nat) : Bits := nibblesToBits (versionNibbles v)

private theorem foldl_add_shift (l : List Nat) (a : Nat) :
    l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ihl => simp only [List.foldl_cons]; rw [ihl (a + x), ihl (0 + x)]; omega

private theorem versionNibblesAux_value (f v : Nat) (h1 : 1 ≤ v) (h2 : v ≤ f + 8) :
    versionOfNibbles (versionNibblesAux f v) = v := by
  induction f generalizing v with
  | zero => simp [versionNibblesAux, versionOfNibbles]; omega
  | succ f ih =>
    by_cases hv : v ≤ 8
    · simp [versionNibblesAux, hv, versionOfNibbles]; omega
    · simp only [versionNibblesAux, hv, ite_false]
      have := ih (v - 8) (by omega) (by omega)
      simp only [versionOfNibbles, List.foldl_cons] at this ⊢
      rw [foldl_add_shift _ (0 + 8)]; omega

theorem versionNibbles_value (v : Nat) (h : 1 ≤ v) :
    versionOfNibbles (versionNibbles v) = v :=
  versionNibblesAux_value v v h (by omega)

private theorem versionNibblesAux_wf (f v : Nat) (h2 : v ≤ f + 8) :
    nibblesWF (versionNibblesAux f v) = true := by
  induction f generalizing v with
  | zero => simp [versionNibblesAux, nibblesWF]; omega
  | succ f ih =>
    by_cases hv : v ≤ 8
    · simp [versionNibblesAux, hv, nibblesWF]; omega
    · simp only [versionNibblesAux, hv, ite_false]
      have h := ih (v - 8) (by omega)
      cases hn : versionNibblesAux f (v - 8) with
      | nil => rw [hn] at h; simp [nibblesWF] at h
      | cons m rest => rw [hn] at h; simp [nibblesWF, h]

theorem versionNibbles_wf (v : Nat) : nibblesWF (versionNibbles v) = true :=
  versionNibblesAux_wf v v (by omega)

/-- 3.2.2 table: "0000 Version 1; 0111 Version 8; 1000 0000 Version 9; 1000 0001 Version 10". -/
theorem version_table :
    readVersion [false, false, false, false] = some (1, []) ∧
    readVersion [false, true, true, true] = some (8, []) ∧
    readVersion [true, false, false, false, false, false, false, false] = some (9, []) ∧
    readVersion [true, false, false, false, false, false, false, true] = some (10, []) := by
  decide

/-- The encoder reproduces the four table rows. -/
theorem versionBits_table :
    versionBits 1 = [false, false, false, false] ∧
    versionBits 8 = [false, true, true, true] ∧
    versionBits 9 = [true, false, false, false, false, false, false, false] ∧
    versionBits 10 = [true, false, false, false, false, false, false, true] := by
  decide

/-- 3.2.2 as written does not make the encoding unique: 1001 0000 and 1000 0001 both read as
version 10 (Observation in the coverage file). -/
theorem version_not_unique :
    readVersion [true, false, false, true, false, false, false, false] = some (10, []) ∧
    readVersion [true, false, false, false, false, false, false, true] = some (10, []) := by
  decide

/-! ## Section 3.2.4. HDT Options -/

/-- 3.2.4 table: the properties that may be specified: `codification`, `format`, and user
defined meta-data. -/
inductive OptionProperty where
  | codification
  | format
  | userDefined (name : String)
  deriving DecidableEq, Repr

/-- The property named by a string. -/
def OptionProperty.ofName (s : String) : OptionProperty :=
  if s = "codification" then .codification
  else if s = "format" then .format
  else .userDefined s

/-- 3.2.4: "The HDT Options are represented as text with a <property>:<value>; scheme." -/
abbrev Options := List (String × String)

/-- 3.2.4: one option as text. -/
def optionText (o : String × String) : List Char := o.1.toList ++ [':'] ++ o.2.toList ++ [';']

/-- 3.2.4 / 3.2: "a final reserved word "$END" MUST be added at the end of the Control
Information to delimit its length". -/
def endMarker : List Char := ['$', 'E', 'N', 'D']

/-- The options and the end marker as text. -/
def optionsText (os : Options) : List Char := os.flatMap optionText ++ endMarker

/-- Restriction implied by the `<property>:<value>;` scheme without escapes: names contain no
`:` and values no `;`; a name does not begin with `$END`, so the end marker is recognised. -/
def Options.TextWF (os : Options) : Prop :=
  ∀ o ∈ os, ':' ∉ o.1.toList ∧ ';' ∉ o.2.toList ∧ ¬ endMarker <+: o.1.toList ∧
    (∀ c ∈ o.1.toList ++ o.2.toList, c.toNat < 128)

/-- Read characters up to and including `stop`; returns the characters before it. -/
def readUntil (stop : Char) : Nat → Bits → Option (List Char × Bits)
  | 0, _ => none
  | fuel + 1, bs => do
      let (c, bs') ← readOctet bs
      if c = stop then pure ([], bs')
      else do
        let (cs, bs'') ← readUntil stop fuel bs'
        pure (c :: cs, bs'')

/-- 3.2.4: read the HDT Options text up to and including `$END`. A property starts at every
position where the end marker is not found. -/
def readOptions : Nat → Bits → Option (Options × Bits)
  | 0, _ => none
  | fuel + 1, bs =>
      match readChars 4 bs with
      | some (cs, rest) =>
          if cs = endMarker then some ([], rest)
          else do
            let (k, bs1) ← readUntil ':' bs.length bs
            let (v, bs2) ← readUntil ';' bs1.length bs1
            let (os, bs3) ← readOptions fuel bs2
            pure ((String.ofList k, String.ofList v) :: os, bs3)
      | none => none

/-! ### Default codifications and formats -/

/-- 4: "Namespace: http://purl.org/HDT/hdt#". -/
def hdtNS : String := "http://purl.org/HDT/hdt#"

/-- 4: "The URI identifying the HDT representation is: http://purl.org/HDT/hdt#hdt". -/
def hdtURI : String := hdtNS ++ "hdt"

/-- 4: "Local name: hdt." -/
def hdtLocalName : String := "hdt"

/-- 3.3.2: "http://purl.org/HDT/hdt#dictionaryPlain". -/
def dictionaryPlain : String := hdtNS ++ "dictionaryPlain"
/-- 3.4.1: "http://purl.org/HDT/hdt#triplesPlain". -/
def triplesPlain : String := hdtNS ++ "triplesPlain"
/-- 3.4.2: "http://purl.org/HDT/hdt#triplesCompact". -/
def triplesCompact : String := hdtNS ++ "triplesCompact"
/-- 3.4.3: "http://purl.org/HDT/hdt#triplesBitmap". -/
def triplesBitmap : String := hdtNS ++ "triplesBitmap"
/-- 3.2.4 table: "http://purl.org/HDT/hdt#globalBitmap" (Section 3.4 does not define it). -/
def globalBitmap : String := hdtNS ++ "globalBitmap"

/-- 3.2.4: "The following table shows the URIs of the codifications by default". -/
def defaultCodification : Component → Option String
  | .dictionary => some dictionaryPlain
  | .triples => some triplesBitmap
  | .both => some globalBitmap
  | .reserved => none

/-- 3.2.4: "The following table shows the formats by default". -/
def defaultFormat : Component → Option String
  | .dictionary => some "text/plain"
  | .triples => some "application/octetstream"
  | .both => some "multipart/mixed"
  | .reserved => none

/-- 3.2.4: "When the codification option is absent, undefined or empty": the value of an
option, empty values counting as absent. -/
def Options.get (os : Options) (k : String) : Option String :=
  match os.find? (fun o => o.1 == k) with
  | some (_, v) => if v = "" then none else some v
  | none => none

/-- 3.2.4: "When HDT Options are present, an HDT Processor MUST observe the specified options
... Otherwise, an HDT Processor may follow the default values. If the Header component is
present and it informs about such information, their values override the default ones. In case
of conflicts, the HDT Options override the information of the Header." and "unless other
information is communicated out of band". The effective value of a property: options, then
Header, then out-of-band information, then the default (the place of out-of-band information
relative to the Header is not stated; Observation). -/
def effectiveValue (opts : Option Options) (hdr : Option Options) (outOfBand : Option String)
    (dflt : Option String) (k : String) : Option String :=
  match (opts.bind (·.get k)) with
  | some v => some v
  | none =>
    match (hdr.bind (·.get k)) with
    | some v => some v
    | none =>
      match outOfBand with
      | some v => some v
      | none => dflt

/-- The effective codification of a component. -/
def effectiveCodification (c : Component) (opts hdr : Option Options)
    (outOfBand : Option String) : Option String :=
  effectiveValue opts hdr outOfBand (defaultCodification c) "codification"

/-- The effective format (MIME type) of a component. -/
def effectiveFormat (c : Component) (opts hdr : Option Options)
    (outOfBand : Option String) : Option String :=
  effectiveValue opts hdr outOfBand (defaultFormat c) "format"

theorem options_override_header (k v : String) (hdr : Options) (h : v ≠ "") :
    effectiveValue (some [(k, v)]) (some hdr) none none k = some v := by
  simp [effectiveValue, Options.get, h]

theorem header_overrides_default (c : Component) (w : String) (hdr : Options)
    (hh : hdr.get "codification" = some w) :
    effectiveCodification c none (some hdr) none = some w := by
  simp [effectiveCodification, effectiveValue, hh]

theorem default_when_absent (c : Component) :
    effectiveCodification c (some []) none none = defaultCodification c := by
  simp [effectiveCodification, effectiveValue, Options.get]

/-! ### Naming rules for user defined properties -/

/-- 3.2.4 naming table: number of leading dollar signs for each component involved
("one unique dollar sign", "two unique dollar signs", "three unique dollar signs"). -/
def Component.dollars : Component → Option Nat
  | .dictionary => some 1
  | .triples => some 2
  | .both => some 3
  | .reserved => none

/-- ASCII alphanumeric. -/
def isAlnumAscii (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

/-- 3.2.4: "Property names MUST start with [k] unique dollar sign(s) ... followed by
alphanumeric characters." The rest is non-empty and alphanumeric, so no further `$`. -/
def validUserName (c : Component) (name : String) : Bool :=
  match c.dollars with
  | none => false
  | some k =>
    let l := name.toList
    l.take k == List.replicate k '$' && !(l.drop k).isEmpty && (l.drop k).all isAlnumAscii

/-- 3.2.4: the components whose properties may appear in the options of a stream carrying
component `c` (Observation: the document does not say whether a stream carrying both
components may use dictionary-only or triples-only names; they are allowed here). -/
def Component.involves : Component → List Component
  | .dictionary => [.dictionary]
  | .triples => [.triples]
  | .both => [.dictionary, .triples, .both]
  | .reserved => []

/-- 3.2.4: well-formed options for a stream of component `c`: every property is
`codification`, `format`, or a user defined name following the naming rules;
"[codification] MUST be an URI" (URI syntax is a parameter `isURI`). -/
def Options.WF (isURI : String → Bool) (c : Component) (os : Options) : Prop :=
  ∀ o ∈ os,
    (o.1 = "codification" ∧ (o.2 = "" ∨ isURI o.2 = true)) ∨
    o.1 = "format" ∨
    (∃ c' ∈ c.involves, validUserName c' o.1 = true)

/-- 3.2.4: "It MUST include all the required information to decode the data." Relative to a
decoder-side predicate `sufficient` (what is required depends on the codification). -/
def Options.SelfContained (sufficient : Options → Prop) (os : Options) : Prop := sufficient os

/-! ## Section 3.2. Control Information -/

/-- 3.2: "The control information has the following structure: HDT Cookie | HDT Format Version |
HDT Component Distinguishing Bits | Presence Bit for HDT Options | [HDT Options]". The cookie is
fixed; the presence bit is `options.isSome`. -/
structure ControlInfo where
  version : Nat
  component : Component
  /-- 3.2.3: "The third bit set to 1 indicates that the current file or stream is a subpart of
  the entire component." -/
  subpart : Bool
  options : Option Options
  deriving DecidableEq, Repr

/-- 3.2 serialisation: cookie, version, three distinguishing bits, presence bit, and, when the
presence bit is 1, the options followed by `$END`. -/
def ControlInfo.toBits (ci : ControlInfo) : Bits :=
  cookieBits ++ versionBits ci.version ++
  [ci.component.bits.1, ci.component.bits.2, ci.subpart, ci.options.isSome] ++
  (match ci.options with
   | some os => charsToBits (optionsText os)
   | none => [])

/-- 3.2 parser: reads a control information block and returns the rest of the stream. -/
def ControlInfo.parse (bs : Bits) : Option (ControlInfo × Bits) := do
  let (ck, bs1) ← readChars 4 bs
  if ck ≠ cookieChars then none else
  let (v, bs2) ← readVersion bs1
  match bs2 with
  | c1 :: c2 :: sub :: pres :: bs3 =>
    if pres then do
      let (os, bs4) ← readOptions bs3.length bs3
      pure ({ version := v, component := Component.ofBits c1 c2, subpart := sub,
              options := some os }, bs4)
    else
      pure ({ version := v, component := Component.ofBits c1 c2, subpart := sub,
              options := none }, bs3)
  | _ => none

/-- 3.2.1: "serves to indicate that the file or stream of which it is a part is HDT core
data": the test used to distinguish HDT streams. -/
def isHdtStream (bs : Bits) : Bool := bs.take 32 == cookieBits

/-- Well-formed control information: version at least 1, not the reserved component, options
well formed. -/
def ControlInfo.WF (isURI : String → Bool) (ci : ControlInfo) : Prop :=
  1 ≤ ci.version ∧ ci.component ≠ .reserved ∧
  (∀ os, ci.options = some os → os.TextWF ∧ os.WF isURI ci.component)

/-! ## Section 2 / 3.4. HDT core data and bodies -/

/-- 2: "Each file or stream belonging to the HDT core data is headed by control information
and followed by the HDT body which can be the full or part of the Dictionary component or the
Triples component or both." A body part, parametric in the dictionary data `D` and triples
data `T`. 3.4: "When the same file or stream comprises both the dictionary component and the
triples component, then a secondary Control Information MUST be included in between the two
streams"; so a stream is a list of (control information, part) sections. -/
inductive BodyPart (D T : Type) where
  | dictionary (d : D)
  | triples (t : T)

/-- The component a body part belongs to. -/
def BodyPart.component {D T : Type} : BodyPart D T → Component
  | .dictionary _ => .dictionary
  | .triples _ => .triples

/-- One file or stream: a first control information, then sections each headed by control
information. -/
structure HdtStream (D T : Type) where
  head : ControlInfo
  sections : List (ControlInfo × BodyPart D T)

/-- 3.2.3 / 3.4: the first control information says what follows; when it says both, the
stream holds a dictionary section and a triples section, each headed by its own (secondary)
control information naming its component; otherwise there is one section of the named
component. -/
def HdtStream.WF {D T : Type} (s : HdtStream D T) : Prop :=
  match s.head.component with
  | .both =>
      s.sections.length = 2 ∧
      (∃ d t ci₁ ci₂, s.sections = [(ci₁, .dictionary d), (ci₂, .triples t)] ∧
        ci₁.component = .dictionary ∧ ci₂.component = .triples)
  | .dictionary => ∃ ci d, s.sections = [(ci, .dictionary d)] ∧ ci = s.head
  | .triples => ∃ ci t, s.sections = [(ci, .triples t)] ∧ ci = s.head
  | .reserved => False

/-- 2: "HDT core data consists of the Dictionary and Triples information of the HDT
representation, whether it is present in a unique or several files or streams. Note that the
optional Header is out of the definition of the HDT core data". -/
structure CoreData (D T : Type) where
  streams : List (HdtStream D T)

/-- 2: "This core data MUST be self-contained, i.e., it MUST contain enough information to
consume the data set." At least: some dictionary part and some triples part are present, and
the (codification-dependent) predicate `enough` holds. -/
def CoreData.SelfContained {D T : Type} (enough : CoreData D T → Prop) (cd : CoreData D T) :
    Prop :=
  (∃ s ∈ cd.streams, ∃ p ∈ s.sections, p.2.component = .dictionary) ∧
  (∃ s ∈ cd.streams, ∃ p ∈ s.sections, p.2.component = .triples) ∧
  enough cd

/-- A full HDT representation: optional Header (RECOMMENDED) and core data. -/
structure HdtDocument (Γ D T : Type) where
  header : Option (Header Γ)
  core : CoreData D T

/-! ## Section 5. Media type and content encoding -/

/-- 5: "The media type of HDT is the media type of their parts." The parts of a document with
their media types (Header in RDF/XML, the normative format; the core parts as their effective
format option). -/
inductive Part where
  | header
  | dictionary
  | triples
  deriving DecidableEq, Repr

/-- 5: "The normative format of the Header is [RDF/XML]." -/
def headerMediaType : String := "application/rdf+xml"

/-- 5: "The Dictionary encoding and its media type MAY be specified in the Control Information
or in the Header (utf8 and plain/text by default respectively)." -/
def section5DictionaryDefaults : String × String := ("utf8", "plain/text")

/-- 5 disagrees with the 3.2.4 table on the default dictionary media type ("plain/text" vs
"text/plain"); Observation. -/
theorem section5_vs_3_2_4 :
    some section5DictionaryDefaults.2 ≠ defaultFormat .dictionary := by decide

/-- 5: the media type of each part: the Header is RDF/XML; the core parts take the effective
format. -/
def mediaTypeOf (opts hdr : Option Options) : Part → Option String
  | .header => some headerMediaType
  | .dictionary => effectiveFormat .dictionary opts hdr none
  | .triples => effectiveFormat .triples opts hdr none

end Owl2Verify.SemWeb.Full.Hdt
