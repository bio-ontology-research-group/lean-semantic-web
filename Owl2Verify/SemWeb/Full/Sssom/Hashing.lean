import Owl2Verify.SemWeb.Full.Sssom.TsvRead
/-!
  Owl2Verify.SemWeb.Full.Sssom.Hashing

  "SSSOM supporting functions" (spec-support) and "Hashing a SSSOM mapping record"
  (spec-support-hashing): the canonical S-expression of a record (Step 0 propagation, Step 1),
  the 64-bit FNV-1a hash of its UTF-8 bytes (Step 2) and its upper-case Base16 text (Step 3),
  with the specification's worked example and its five test vectors checked end to end from the
  SSSOM/TSV text (`hash_example`, `hash_tv1` .. `hash_tv5`).

  Choices (see Observations): S-expression lengths count UTF-8 octets (RFC 9804 canonical
  form); a multi-valued slot's values are converted (entity references expanded) and then
  sorted; an extension of a type outside the table ("unspecified") is converted by its value
  kind (a decimal by the floating-point rule, which reproduces test vector 5).
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-! ## UTF-8, FNV-1a 64, Base16 -/

/-- UTF-8 encoding of one character (RFC 3629). -/
def utf8Char (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- UTF-8 bytes of a character list. -/
def utf8 (l : List Char) : List Nat := l.flatMap utf8Char

/-- FNV-1a 64-bit parameters: offset basis and prime. -/
def fnvOffset : Nat := 14695981039346656037
def fnvPrime : Nat := 1099511628211

/-- One FNV-1a step: XOR the byte, then multiply by the prime modulo 2^64. -/
def fnvStep (h b : Nat) : Nat := ((h ^^^ b) * fnvPrime) % 18446744073709551616

/-- The 64-bit FNV-1a hash of a byte sequence. -/
def fnv1a64 (bs : List Nat) : Nat := bs.foldl fnvStep fnvOffset

/-- Upper-case hexadecimal digit. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Base16 (RFC 4648), upper case, of a 64-bit value written most significant digit first. -/
def hex16 (h : Nat) : String :=
  String.ofList ((List.range 16).reverse.map fun i => hexDigit ((h / 16 ^ i) % 16))

/-- The eight bytes of a 64-bit value, least significant first (little-endian). -/
def bytesLE (h : Nat) : List Nat := (List.range 8).map fun i => (h / 256 ^ i) % 256

/-- Step 3: "Encode the hash computed in step 2 into uppercase hexadecimal". The text does not
fix the byte order; the worked example and every test vector encode the eight bytes of the
hash in little-endian order (see Observations), which is what this function does. -/
def hashText (h : Nat) : String :=
  String.ofList ((bytesLE h).flatMap fun b => [hexDigit (b / 16), hexDigit (b % 16)])

/-- FNV-1a test values (the published reference values of the 64-bit FNV-1a function). -/
example : fnv1a64 [] = 0xcbf29ce484222325 := by decide
example : fnv1a64 (utf8 ['a']) = 0xaf63dc4c8601ec8c := by decide +kernel

/-! ## Canonical S-expression -/

/-- `N:V`, where N is the length of V (in UTF-8 octets). Built as a character list. -/
def netstring (v : List Char) : List Char := natDigits (utf8 v).length ++ ':' :: v

/-- Expand an entity reference with the set's prefix map (an IRI stays as it is). -/
def expandRef (cm : PrefixMap) (v : String) : String := (expandCurie (effectivePrefixes cm) v).getD v

/-- Conversion of one standard value: floating point by "Formatting floating-point values"
(ties away from zero), enumeration by its permissible value, date as `YYYY-MM-DD`, entity
reference expanded, anything else its string value. -/
def hashAtom (cm : PrefixMap) : Atom → String
  | .num d => formatFloat .halfAway d
  | .date d => d.iso
  | .ref v => expandRef cm v
  | .str s | .uri s | .enum s | .dateTime s => s
  | .bool b => if b then "true" else "false"
  | .int i => if i < 0 then "-" ++ natStr i.natAbs else natStr i.natAbs

/-- One slot element `(N:SLOTNAME ...)`. -/
def slotSexp (cm : PrefixMap) (s : Slot) (vs : List Atom) : List Char :=
  '(' :: netstring (toL s.name) ++
  (if s.multivalued then
     '(' :: ((sortBy ltL (vs.map fun a => toL (hashAtom cm a))).flatMap netstring) ++ [')']
   else match vs with
     | a :: _ => netstring (toL (hashAtom cm a))
     | [] => []) ++ [')']

/-- Extension value conversion table ("Converting extension values to string"). -/
def hashExtAtom (cm : PrefixMap) (hint : String) (a : Atom) : String :=
  if hint == "https://w3id.org/linkml/Uriorcurie" then
    match a with | .ref v | .str v => expandRef cm v | _ => hashAtom cm a
  else hashAtom cm a

/-- The extensions element `(10:extensions((N:PROP N:V)...))`, values sorted on their property. -/
def extSexp (cm : PrefixMap) (ds : List ExtDef) (r : Rec) : List Char :=
  if r.ext.isEmpty then []
  else
    let items := r.ext.map fun (k, a) =>
      let d := defFor ds k
      (toL (extProperty cm d), toL (hashExtAtom cm (extTypeHint cm d) a))
    let sorted := sortBy (fun x y => ltL x.1 y.1) items
    toL "(10:extensions(" ++ sorted.flatMap (fun (p, v) => '(' :: netstring p ++ netstring v ++ [')']) ++
      toL "))"

/-- Step 1: "Start with (7:mapping(", every slot of the `Mapping` class in the order of the LinkML
model except `record_id` and `mapping_cardinality`, skipping slots without a value, then the
extensions, then "))". -/
def recordSexp (cm : PrefixMap) (ds : List ExtDef) (r : Rec) : List Char :=
  toL "(7:mapping(" ++
  (mappingSlots.filter fun s => s != .record_id && s != .mapping_cardinality).flatMap
    (fun s => if r.has s then slotSexp cm s (r.get s) else []) ++
  extSexp cm ds r ++ toL "))"

/-- The SSSOM hashing function: Step 0 (the caller passes a record of a propagated set), Steps
1 to 3. -/
def recordHash (cm : PrefixMap) (ds : List ExtDef) (r : Rec) : String :=
  hashText (fnv1a64 (utf8 (recordSexp cm ds r)))

/-- Hashes of all records of a set read from SSSOM/TSV (Step 0: `readTsvL` propagates). -/
def tsvHashes (text : List Char) : Option (List String) :=
  (readTsvL refYaml {} text).map fun ms => ms.mappings.map (recordHash ms.curieMap ms.extDefs)

/-- S-expressions of all records of a set read from SSSOM/TSV. -/
def tsvSexps (text : List Char) : Option (List (List Char)) :=
  (readTsvL refYaml {} text).map fun ms => ms.mappings.map (recordSexp ms.curieMap ms.extDefs)

/-! ## The worked example and the test vectors (columns separated by tabs; the published text
renders the tabs as spaces) -/

def hashExampleTsv : List Char :=
  chars! "#curie_map:\n#  FBbt: http://purl.obolibrary.org/obo/FBbt_\n#  UBERON: http://purl.obolibrary.org/obo/UBERON_\n#  orcid: https://orcid.org/\n#  semapv: https://w3id.org/semapv/vocab/\n#  skos: http://www.w3.org/2004/02/skos/core#\n#mapping_set_id: https://example.org/sets/4FC65A74-A75A-4CCC-8679-907D235C9FAC\n#license: https://creativecommons.org/licenses/by/4.0/\nsubject_id\tpredicate_id\tobject_id\tmapping_justification\tcreator_id\nFBbt:00001234\tskos:exactMatch\tUBERON:0005678\tsemapv:ManualMappingCuration\torcid:0000-0000-5678-1234|orcid:0000-0000-1234-5678\n"

/-- The S-expression of the worked example (whitespace removed, as the text requires). -/
theorem sexp_example : tsvSexps hashExampleTsv = some
    [chars! "(7:mapping((10:subject_id44:http://purl.obolibrary.org/obo/FBbt_00001234)(12:predicate_id46:http://www.w3.org/2004/02/skos/core#exactMatch)(9:object_id45:http://purl.obolibrary.org/obo/UBERON_0005678)(21:mapping_justification51:https://w3id.org/semapv/vocab/ManualMappingCuration)(10:creator_id(37:https://orcid.org/0000-0000-1234-567837:https://orcid.org/0000-0000-5678-1234))))"] := by
  decide +kernel

/-- "would yield the following final value: 0A442FB005783031". -/
theorem hash_example : tsvHashes hashExampleTsv = some ["0A442FB005783031"] := by decide +kernel

def tv1 : List Char :=
  chars! "#curie_map:\n#  FOODON: http://purl.obolibrary.org/obo/FOODON_\n#  KF_FOOD: https://kewl-foodie.ince/food/\n#  semapv: https://w3id.org/semapv/vocab/\n#  skos: http://www.w3.org/2004/02/skos/core#\n#  wikidata: https://www.wikidata.org/wiki/\n#mapping_set_id: https://example.org/sets/94AC84D6-A64D-4C96-BFDA-3487F5C1E242\n#license: https://creativecommons.org/licenses/by/4.0/\n#subject_source: KF_FOOD:DB\n#object_source: wikidata:Q55118395\n#object_source_version: http://purl.obolibrary.org/obo/foodon/releases/2022-02-01/foodon.owl\nsubject_id\tpredicate_id\tobject_id\tmapping_justification\tconfidence\tmapping_date\nKF_FOOD:F001\tskos:exactMatch\tFOODON:00002473\tsemapv:ManualMappingCuration\t0.95\t2022-05-02\n"

theorem sexp_tv1 : tsvSexps tv1 = some
    [chars! "(7:mapping((10:subject_id34:https://kewl-foodie.ince/food/F001)(12:predicate_id46:http://www.w3.org/2004/02/skos/core#exactMatch)(9:object_id46:http://purl.obolibrary.org/obo/FOODON_00002473)(21:mapping_justification51:https://w3id.org/semapv/vocab/ManualMappingCuration)(14:subject_source32:https://kewl-foodie.ince/food/DB)(13:object_source39:https://www.wikidata.org/wiki/Q55118395)(21:object_source_version68:http://purl.obolibrary.org/obo/foodon/releases/2022-02-01/foodon.owl)(12:mapping_date10:2022-05-02)(10:confidence4:0.95)))"] := by
  decide +kernel

theorem hash_tv1 : tsvHashes tv1 = some ["97170EB542E9AE8F"] := by decide +kernel

def tv2 : List Char :=
  chars! "#curie_map:\n#  FBbt: http://purl.obolibrary.org/obo/FBbt_\n#  UBERON: http://purl.obolibrary.org/obo/UBERON_\n#  semapv: https://w3id.org/semapv/vocab/\n#  skos: http://www.w3.org/2004/02/skos/core#\n#  example: https://example.org/sets/record-id#\n#mapping_set_id: https://example.org/sets/49C94FAF-0D26-4E29-AF9B-192793BDBD08\n#license: https://creativecommons.org/licenses/by/4.0/\nrecord_id\tsubject_id\tpredicate_id\tobject_id\tmapping_justification\nexample:0000001\tFBbt:0009124\tskos:exactMatch\tUBERON:0000003\tsemapv:LexicalMatching\n"

theorem hash_tv2 : tsvHashes tv2 = some ["18F3436E89AA1AA2"] := by decide +kernel

def tv3 : List Char :=
  chars! "#curie_map:\n#  HP: http://purl.obolibrary.org/obo/HP_\n#  MP: http://purl.obolibrary.org/obo/MP_\n#  semapv: https://w3id.org/semapv/vocab/\n#  skos: http://www.w3.org/2004/02/skos/core#\n#mapping_set_id: https://example.org/sets/E9BAA638-E4A8-4EA1-A90A-E492F27FDDDC\n#license: https://creativecommons.org/licenses/by/4.0/\n#mapping_provider: https://w3id.org/sssom/core_team\nsubject_id\tpredicate_id\tobject_id\tmapping_justification\tsimilarity_score\nHP:0009124\tskos:exactMatch\tMP:0000003\tsemapv:LexicalSimilarityThresholdMatching\t0.8\n"

theorem hash_tv3 : tsvHashes tv3 = some ["0D45A2E8C64EBD65"] := by decide +kernel

def tv4 : List Char :=
  chars! "#curie_map:\n#  COMENT: https://example.com/entities/\n#  EXPROP: https://example.org/properties/\n#  linkml: https://w3id.org/linkml/\n#  ORGENT: https://example.org/entities/\n#  semapv: https://w3id.org/semapv/vocab/\n#  skos: http://www.w3.org/2004/02/skos/core#\n#  xsd: http://www.w3.org/2001/XMLSchema#\n#mapping_set_id: https://example.org/sets/E0FE2493-6A67-4F2E-B61A-C36E2AEA22CD\n#license: https://creativecommons.org/licenses/by/4.0/\n#extension_definitions:\n#  - slot_name: ext_bar\n#    property: EXPROP:barProperty\n#    type_hint: xsd:integer\n#  - slot_name: ext_baz\n#    property: EXPROP:bazProperty\n#    type_hint: linkml:Uriorcurie\nsubject_id\tsubject_label\tpredicate_id\tobject_id\tobject_label\tmapping_justification\text_bar\text_baz\nORGENT:0001\talice\tskos:closeMatch\tCOMENT:0011\talpha\tsemapv:ManualMappingCuration\t111\tORGENT:BAZ_0001\n"

theorem sexp_tv4 : tsvSexps tv4 = some
    [chars! "(7:mapping((10:subject_id33:https://example.org/entities/0001)(13:subject_label5:alice)(12:predicate_id46:http://www.w3.org/2004/02/skos/core#closeMatch)(9:object_id33:https://example.com/entities/0011)(12:object_label5:alpha)(21:mapping_justification51:https://w3id.org/semapv/vocab/ManualMappingCuration)(10:extensions((42:https://example.org/properties/barProperty3:111)(42:https://example.org/properties/bazProperty37:https://example.org/entities/BAZ_0001)))))"] := by
  decide +kernel

theorem hash_tv4 : tsvHashes tv4 = some ["66BD0A57A976A109"] := by decide +kernel

def tv5 : List Char :=
  chars! "#curie_map:\n#  COMENT: https://example.com/entities/\n#  EXPROP: https://example.org/properties/\n#  ORGENT: https://example.org/entities/\n#  rdfs: http://www.w3.org/2000/01/rdf-schema#\n#  semapv: https://w3id.org/semapv/vocab/\n#  skos: http://www.w3.org/2004/02/skos/core#\n#  xsd: http://www.w3.org/2001/XMLSchema#\n#mapping_set_id: https://example.org/sets/411166A0-A68F-49D2-8AEE-35EA31AC9725\n#license: https://creativecommons.org/licenses/by/4.0/\n#extension_definitions:\n#  - slot_name: ext_accuracy\n#    property: EXPROP:accuracy\n#    type_hint: xsd:float\n#  - slot_name: ext_verified\n#    property: EXPROP:verified\n#    type_hint: xsd:boolean\n#  - slot_name: ext_verification_date\n#    type_hint: xsd:date\n#  - slot_name: ext_timestamp\n#    property: EXPROP:timestamp\n#    type_hint: xsd:dateTime\n#  - slot_name: ext_see_also\n#    property: rdfs:seeAlso\n#    type_hint: xsd:anyURI\nsubject_id\tpredicate_id\tobject_id\tmapping_justification\text_accuracy\text_verified\text_verification_date\text_timestamp\text_see_also\nORGENT:0002\tskos:exactMatch\tCOMENT:0022\tsemapv:ManualMappingCuration\t99.1234\ttrue\t2026-07-31\t2026-07-31T11:11:11+01:00\thttps://example.org/\n"

theorem sexp_tv5 : tsvSexps tv5 = some
    [chars! "(7:mapping((10:subject_id33:https://example.org/entities/0002)(12:predicate_id46:http://www.w3.org/2004/02/skos/core#exactMatch)(9:object_id33:https://example.com/entities/0022)(21:mapping_justification51:https://w3id.org/semapv/vocab/ManualMappingCuration)(10:extensions((42:http://sssom.invalid/ext_verification_date10:2026-07-31)(44:http://www.w3.org/2000/01/rdf-schema#seeAlso20:https://example.org/)(39:https://example.org/properties/accuracy6:99.123)(40:https://example.org/properties/timestamp25:2026-07-31T11:11:11+01:00)(39:https://example.org/properties/verified4:true)))))"] := by
  decide +kernel

theorem hash_tv5 : tsvHashes tv5 = some ["1058491DA22C623E"] := by decide +kernel

/-! ## The rounding table of "Formatting floating-point values" -/

example : formatFloat .halfAway ⟨7832, 4⟩ = "0.783" ∧ formatFloat .halfAway ⟨7835, 4⟩ = "0.784" ∧
    formatFloat .halfAway ⟨7836, 4⟩ = "0.784" ∧ formatFloat .halfAway ⟨-7832, 4⟩ = "-0.783" ∧
    formatFloat .halfAway ⟨-7836, 4⟩ = "-0.784" ∧ formatFloat .halfAway ⟨-7835, 4⟩ = "-0.784" := by
  decide +kernel

/-- "0.7 MUST NOT be written as .7" nor "0.700". -/
example : formatFloat .halfAway ⟨700, 3⟩ = "0.7" := by decide +kernel

/-- The most-significant-first reading of Step 3 would give the byte-reversed text of the
worked example's published value. -/
theorem hash_example_big_endian :
    (readTsvL refYaml {} hashExampleTsv).map (fun ms => ms.mappings.map
      (fun r => hex16 (fnv1a64 (utf8 (recordSexp ms.curieMap ms.extDefs r))))) =
    some ["31307805B02F440A"] := by decide +kernel

/-- The two rounding rules of the specification differ on a negative tie: canonical SSSOM/TSV
("rounding up if both neighbours are equidistant") and hashing ("rounding half away from
zero"). -/
theorem rounding_rules_differ :
    formatFloat .halfUp ⟨-7835, 4⟩ = "-0.783" ∧ formatFloat .halfAway ⟨-7835, 4⟩ = "-0.784" := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Sssom
